// ======================================================================
// Uni Cleaner
// ----------------------------------------------------------------------
//
// 各処理:
//   [1] コピーガード突破 (下部 3. enableCopyPaste)
//        各iframe内windowのcopyリスナー (バブル段階でpreventDefaultて親へ検知通知)
//        より先に window/document のキャプチャ段階でガードを実行。
//        stopImmediatePropagation でサイト側listenerへ到達させずにclipboardData
//        に整形済みテキストを書き込む → 検知ポップアップを出さずコピーを行う
//   [2] テキスト抽出・整形 (下部 1. extractTextFromRange / フェーズA〜E)
//        A. Rangeが含む生きたDOMノードを走査し run トークン化
//        B. 丸数字マーカー(裸数字)の判定
//        C. 字下げ復元・空行復元の基準値(等幅1文字幅・行送り pitch)を算出
//        D. 縦区間の重なりで行を組み立て、字下げ・空行・注釈・行末を整形
//        E. ソフトラップ(視覚的に折り返された論理行)の継続行を連結
//   [3] 注釈・ノイズ除去 (フェーズB / D 内)
//        Unicode丸囲み数字(❶①等、括弧付き「(❸)」は括弧ごと)・非表示要素・全角空白(U+3000)等の行末ゴミを除去
//   [4] 最終整形 (下部 2. cleanAndFormatCode)
//        前後の不要な空行をトリミング
//
// 対象: https://app.d-text-service.jp/*  (manifest: all_frames, document_start)
// ======================================================================

// ======================================================================
// 1. 固定レイアウトテキストレイヤーの「縦座標(top/height)」の重なりから
//    改行を再現して丸数字マーカーや非表示要素などの不要な要素を除去する
// ======================================================================

// 注釈マーカーとして除去する丸囲み数字。①②… / ❶❷… / ➀➁… / 負丸囲み・二重丸囲み / 21以上の丸囲み数字
// などを対象にする (丸囲み「文字」は対象外)
const CIRCLED_NUM = "[①-⑳⓪-⓿❶-➓㉑-㉟㊱-㊿]";

// 括弧で囲まれた注釈(例:「（❸）」)は空括弧を残さないよう括弧ごと除去する
// createClosure()のように丸囲み数字を含まない括弧は対象外とする
const BRACKETED_CIRCLED_RE = new RegExp(
  "[（(【〔\\[]\\s*" + CIRCLED_NUM + "+\\s*[）)】〕\\]]",
  "g",
);
// 行末の「; ❶」などの残った単独の丸囲み数字は直前の空白ごと除去する
const CIRCLED_MARKER_RE = new RegExp("\\s*" + CIRCLED_NUM + "+", "g");

const extractTextFromRange = (range) => {
  if (!range) return "";

  const getStyleNum = (styleAttr, prop) => {
    const m = styleAttr.match(new RegExp(prop + "\\s*:\\s*([\\d.-]+)px", "i"));
    return m ? parseFloat(m[1]) : null;
  };

  // 2つの縦区間 [top, top+height] が重なっていれば同じ行とみなす
  const overlaps = (a, b) =>
    a.top !== null &&
    b.top !== null &&
    a.top < b.top + b.height &&
    b.top < a.top + a.height;

  // CSSクラス経由の非表示・画面外配置なども含めて総合判定する
  const isElementHidden = (el) => {
    if (el.hidden || el.getAttribute("aria-hidden") === "true") return true;
    let cs;
    try {
      cs = window.getComputedStyle(el);
    } catch (e) {
      return false;
    }
    if (!cs) return false;
    if (
      cs.display === "none" ||
      cs.visibility === "hidden" ||
      cs.opacity === "0"
    ) {
      return true;
    }
    if (
      el.offsetParent === null &&
      cs.position !== "fixed" &&
      cs.position !== "sticky"
    ) {
      return true;
    }
    return false;
  };

  const isStandardBlock = (tagName) =>
    ["div", "p", "li", "tr", "h1", "h2", "h3", "h4", "h5", "h6"].includes(
      tagName,
    );

  // ------------------------------------------------------------------
  // フェーズA: Rangeが実際に含む生きたDOMノードを走査して
  //  「top/heightを持つ独立した1行分の塊(run)」単位でトークン列を作る
  // ------------------------------------------------------------------
  const tokens = [];

  const walk = (node, runCtx) => {
    if (!range.intersectsNode(node)) return;

    if (node.nodeType === Node.TEXT_NODE) {
      let value = node.nodeValue;
      let start = 0;
      let end = value.length;
      if (node === range.startContainer) start = range.startOffset;
      if (node === range.endContainer) end = range.endOffset;
      if (start >= end) return;
      const text = value.slice(start, end);
      if (runCtx) {
        runCtx.text += text;
      } else {
        tokens.push({
          type: "run",
          top: null,
          height: null,
          text,
          isZeroSize: false,
        });
      }
      return;
    }

    if (node.nodeType !== Node.ELEMENT_NODE) return;
    if (isElementHidden(node)) return;

    const tagName = node.tagName.toLowerCase();
    if (tagName === "br") {
      tokens.push({ type: "br" });
      return;
    }

    const styleAttr = node.getAttribute("style") || "";
    const top = getStyleNum(styleAttr, "top");
    const height = getStyleNum(styleAttr, "height");

    let nextRunCtx = runCtx;
    if (top !== null && height !== null && !runCtx) {
      // このノードがtop/heightを持つ「1行分の塊」の起点
      const width = getStyleNum(styleAttr, "width");
      // 行のマージンx(left)と、実際に文字が始まるx(contentLeft)を別々に求める。
      //  ・left        = 子孫spanの最小left (先頭スペーサーを含む=左マージン)
      //  ・contentLeft = 非空白テキストを持つ子孫spanの最小left（実際の字下げ位置）
      // 字下げが「別のスペーサーrun」ではなく「run内の先頭スペース」で表現される
      // よって教材でも両者の差から正しい字下げ量を復元できる。
      let left = getStyleNum(styleAttr, "left");
      let contentLeft = null;
      const descs = node.querySelectorAll("*");
      for (let k = 0; k < descs.length; k++) {
        const l = getStyleNum(descs[k].getAttribute("style") || "", "left");
        if (l === null) continue;
        if (left === null || l < left) left = l;
        if (
          (descs[k].textContent || "").trim() !== "" &&
          (contentLeft === null || l < contentLeft)
        ) {
          contentLeft = l;
        }
      }
      if (contentLeft === null) contentLeft = left;
      nextRunCtx = {
        type: "run",
        top,
        height,
        left,
        contentLeft,
        text: "",
        isZeroSize: width === 0 && height === 0,
      };
      tokens.push(nextRunCtx);
    } else if (
      (top === null || height === null) &&
      !runCtx &&
      isStandardBlock(tagName)
    ) {
      // top/heightを持たない一般的な固定レイアウトでもブロック要素境界で改行する
      tokens.push({ type: "br" });
    }

    for (let i = 0; i < node.childNodes.length; i++) {
      walk(node.childNodes[i], nextRunCtx);
    }
  };

  walk(range.commonAncestorContainer, null);

  // ------------------------------------------------------------------
  // フェーズB: 丸数字マーカーの判定
  //  「1〜2桁の数字だけのrun」かつ「直前の実runと行が重ならない(=段落の
  //  先頭に単独で現れる)」かつ「直後の実runとは行が重なる(=同じ行に本文が
  //  続く)」場合のみマーカーとして除去対象にする。
  //  文中に埋め込まれた数字(例:「30文字」の「30」)は前後どちらかの本文と
  //  同じ行を共有しているため、この条件では対象外になる。
  //  ページ番号のように同じ行に他のテキストが続かない孤立数字も対象外とする。
  // ------------------------------------------------------------------
  const realRunTokens = tokens.filter((t) => t.type === "run" && !t.isZeroSize);
  for (let i = 0; i < realRunTokens.length; i++) {
    const t = realRunTokens[i];
    if (!/^\d{1,2}$/.test(t.text.trim())) continue;

    const prev = i > 0 ? realRunTokens[i - 1] : null;
    const next = i < realRunTokens.length - 1 ? realRunTokens[i + 1] : null;
    const startsNewLine = !prev || !overlaps(t, prev);
    const continuesToNext = next && overlaps(t, next);
    if (startsNewLine && continuesToNext) {
      t.isMarker = true;
    }
  }

  // ------------------------------------------------------------------
  // フェーズC: 字下げ復元・空行復元のための基準値を求める
  //  ・インデントは半角スペースではなく left 座標(px)で表現されるため、
  //    等幅1文字の幅(charWidth)を推定してスペース数へ換算する。
  //  ・空行は run が存在せず「行送り(pitch)の約2倍の縦ギャップ」として
  //    現れるため、pitch を求めてギャップから空行を復元する。
  // ------------------------------------------------------------------
  // 選択範囲内のASCII spanの「幅/文字数」の中央値から等幅1文字の幅を推定する
  let charWidth = null;
  const rootEl =
    range.commonAncestorContainer.nodeType === Node.ELEMENT_NODE
      ? range.commonAncestorContainer
      : range.commonAncestorContainer.parentElement;
  if (rootEl && rootEl.querySelectorAll) {
    const cws = [];
    const spans = rootEl.querySelectorAll("span");
    for (let k = 0; k < spans.length; k++) {
      const sp = spans[k];
      if (!range.intersectsNode(sp)) continue;
      const wd = getStyleNum(sp.getAttribute("style") || "", "width");
      const txt = sp.textContent || "";
      if (wd && txt.length >= 3 && /^[\x20-\x7E]+$/.test(txt)) {
        cws.push(wd / txt.length);
      }
    }
    if (cws.length) {
      cws.sort((a, b) => a - b);
      charWidth = cws[Math.floor(cws.length / 2)];
    }
  }

  // 行送り(pitch) = 連続する行のtop差の中央値
  // (大多数の行は1行送りなので、中央値が「1行分の送り量」の基準になる)
  let linePitch = null;
  {
    const lineTops = [];
    let lastTop = null;
    for (const t of realRunTokens) {
      if (t.isMarker || t.top === null) continue;
      if (lastTop === null || Math.abs(t.top - lastTop) > (t.height || 1)) {
        lineTops.push(t.top);
        lastTop = t.top;
      }
    }
    const gaps = [];
    for (let i = 1; i < lineTops.length; i++) {
      const g = lineTops[i] - lineTops[i - 1];
      if (g > 0) gaps.push(g);
    }
    if (gaps.length) {
      gaps.sort((a, b) => a - b);
      linePitch = gaps[Math.floor(gaps.length / 2)];
    }
  }

  // ------------------------------------------------------------------
  // フェーズD: 縦区間の重なり判定で行を組み立てる (字下げ・空行も復元する)
  // ------------------------------------------------------------------
  let lines = [];
  const lineIndents = []; // 各行の字下げ量 (折返し継続行の検出用。空行等は null)
  let currentLine = "";
  let lastRealRange = null;
  let lineMarginX = null; // 行内の全runの最小x (=その行の左マージン。字下げ基準)
  let lineContentX = null; // 行内の非空白runの最小x (=実際の字下げ位置)
  let prevLineTop = null; // 直前の行のtop (空行ギャップ算出用)

  const flushLine = () => {
    // U+00A0(NBSP)を半角スペースに直して行末の余分な空白(全角空白U+3000含む)を除去する
    // JSの \s は U+00A0 / U+3000 も含むので行末除去はこれでok
    // 丸囲み数字の注釈マーカー(❶ や (❸) など)を除去してから空白を正規化
    // 括弧付きは括弧ごと、単独は直前の空白ごと消し、最後に U+00A0 を半角化・行末除去
    let text = currentLine
      .replace(BRACKETED_CIRCLED_RE, "")
      .replace(CIRCLED_MARKER_RE, "")
      .replace(/ /g, " ")
      .replace(/\s+$/, "");
    // 行頭のx座標（左マージンからの差）から字下げ (先頭スペース) を復元する。
    // 基準を「その行自身のマージン」にすることで本文が混在する選択でも
    // グローバル基準の汚染を受けずコードの字下げだけを正しく復元できる
    let indent = null;
    if (
      charWidth &&
      lineMarginX != null &&
      lineContentX != null &&
      text.trim() !== ""
    ) {
      indent = Math.max(
        0,
        Math.round((lineContentX - lineMarginX) / charWidth),
      );
      text = " ".repeat(indent) + text.replace(/^\s+/, "");
    }
    lines.push(text);
    lineIndents.push(indent);
    currentLine = "";
    lineMarginX = null;
    lineContentX = null;
  };

  for (const token of tokens) {
    if (token.type === "br") {
      flushLine();
      lastRealRange = null;
      prevLineTop = null;
      continue;
    }
    if (token.isMarker) continue;
    if (token.isZeroSize) {
      currentLine += token.text;
      continue;
    }
    if (token.top !== null) {
      if (lastRealRange && !overlaps(token, lastRealRange)) {
        flushLine();
        // 行送りの約2倍以上の縦ギャップは空行として復元する
        if (linePitch && prevLineTop != null) {
          const blanks = Math.round((token.top - prevLineTop) / linePitch) - 1;
          for (let b = 0; b < blanks && b < 2; b++) {
            lines.push("");
            lineIndents.push(null);
          }
        }
        prevLineTop = token.top;
      } else if (prevLineTop === null) {
        prevLineTop = token.top;
      }
      lastRealRange = token;
    }
    if (
      token.left != null &&
      (lineMarginX === null || token.left < lineMarginX)
    ) {
      lineMarginX = token.left;
    }
    if (
      token.contentLeft != null &&
      token.text.trim() !== "" &&
      (lineContentX === null || token.contentLeft < lineContentX)
    ) {
      lineContentX = token.contentLeft;
    }
    currentLine += token.text;
  }
  flushLine();

  // ------------------------------------------------------------------
  // フェーズE: ソフトラップ(視覚的に折り返された1論理行)の継続行を連結する
  //  継続部分はこのレンダラでは左マージン（インデント0）に流し込まれる。
  //  「インデント0の行が前後どちらもより深いインデントに挟まれる」配置は、
  //  正しいコードの字下げでは起こり得ない（例: 4→0→4）ため、折返し継続行と
  //  判定して前行へ連結する。連結時に前行末尾の折返し記号(矢印系グリフ)は
  //  汎用的に取り除く (特定の記号に依存しない)
  // ------------------------------------------------------------------
  const ARROW_AT_END = /[←-⇿➔-➿⬀-⯿]\s*$/;
  const joined = [];
  for (let i = 0; i < lines.length; i++) {
    const isWrapContinuation =
      joined.length > 0 &&
      i > 0 &&
      i < lines.length - 1 &&
      lineIndents[i] === 0 &&
      lines[i].trim() !== "" &&
      lineIndents[i - 1] > 0 &&
      lineIndents[i + 1] > 0;
    if (isWrapContinuation) {
      const prev = joined[joined.length - 1]
        .replace(ARROW_AT_END, "")
        .replace(/\s+$/, "");
      joined[joined.length - 1] = prev + lines[i].replace(/^\s+/, "");
    } else {
      joined.push(lines[i]);
    }
  }

  return joined.join("\n");
};

// ======================================================================
// 2. 文字列の最終整形 (不要な空行トリミングのみ)
// ======================================================================
const cleanAndFormatCode = (text) => {
  if (!text) return "";

  let lines = text.split(/\r?\n/);

  // 前後の不要な空行をトリミング
  while (lines.length > 0 && lines[0].trim() === "") lines.shift();
  while (lines.length > 0 && lines[lines.length - 1].trim() === "") lines.pop();

  return lines.join("\n");
};

// ======================================================================
// 3. イベント横取りと安全装置
// ======================================================================
const enableCopyPaste = () => {
  // 選択範囲から整形済みテキストを生成する (改行再現・丸数字除去・空行整理込み)
  const buildClipboardText = () => {
    const selection = window.getSelection();
    if (!selection || selection.rangeCount === 0) return null;
    let finalCode = "";
    try {
      const extractedText = extractTextFromRange(selection.getRangeAt(0));
      finalCode = cleanAndFormatCode(extractedText);
    } catch (err) {
      finalCode = selection.toString().replace(/\u00A0/g, " ");
    }
    if (!finalCode) finalCode = selection.toString().replace(/\u00A0/g, " ");
    return finalCode;
  };

  // コピーガード突破の要:
  // サイト側の阻止listenerは iframe 内 window の「バブル」段階に登録されている。
  // window / document の「キャプチャ」段階に先回りで登録して
  // stopImmediatePropagation() でサイト側listenerへイベントが到達する前に握りつぶす。
  // これにより、サイト側listenerが既に登録済みでも確実に無効化できる
  // (実ページで親フレームへのコピー検知通知がゼロになることを確認済)
  const guard = (e) => {
    e.stopImmediatePropagation();
    const text = buildClipboardText();
    e.preventDefault();
    if (e.clipboardData && text != null) {
      e.clipboardData.setData("text/plain", text);
    }
  };

  // windowとdocumentの両方・キャプチャ段階に登録して確実に最優先で走らせる
  [window, document].forEach((target) => {
    target.addEventListener("copy", guard, true);
    target.addEventListener("cut", guard, true);
  });

  // 右クリック・選択阻止だけは伝播を止めて緩和 (コピー本体は上の guard が担当)
  ["contextmenu", "selectstart"].forEach((event) => {
    document.addEventListener(event, (e) => e.stopPropagation(), true);
  });
};

enableCopyPaste(); // 初期化
