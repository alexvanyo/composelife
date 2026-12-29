/-
 * Copyright 2026 The Android Open Source Project
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 -/

import proofs.KotlinJvmEquiv.Material3CardWrappersEquiv
import proofs.KotlinJvmEquiv.Material3TextEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

/-!
# End-to-End Material 3 `Surface`/`Card` → `LocalContentColor` → `Text` WCAG 2.1 AA Corollary
-/

/-- **End-to-End Material 3 UI Bytecode WCAG 2.1 AA Corollary**:
    For BOTH Desktop Light and Dark themes (`darkTheme : Bool`), ANY `Text` inside a default
    `Card` or `ElevatedCard` (with default `color = Color.Unspecified` and `style = LocalTextStyle.current`):
    1. Real lifted `CardKt.Card` / `CardKt.ElevatedCard` paints background `bg` (`surfaceContainerHighest` /
       `surfaceContainerLow`) and provides `LocalContentColor = fg` (`onSurface`);
    2. Real lifted `TextKt.Text-Nvy7gAk` running under that exact provided `LocalContentColor` renders
       with foreground color `fg`;
    3. The actual painted `(fg, bg)` pair satisfies exact WCAG 2.1 AA (`≥ 4.5 : 1`) for ALL font sizes & weights! -/
theorem m3_desktop_card_to_text_end_to_end_wcagAA (darkTheme : Bool) (txt : String)
    (fontSizeSp : Nat) (isBold : Bool) :
    let s := if darkTheme then m3csDefaultDarkScheme48 else m3csDefaultLightScheme48
    let m := m3DefaultColorScheme darkTheme
    let hp0 := m3scExecHeap m.onSurface (i32ToFloat32 0) true
    ∃ bgCard fgCard bgElev fgElev endStCard endStTextCard endStElev endStTextElev,
      -- Default Card -> Text
      runJvmRes m3uiCardHooks 420 CardKt_Card_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) hp0) = some (.unit, endStCard) ∧
      endStCard.heap.lastBackgroundColor = some bgCard ∧
      endStCard.heap.providedContentColor = some fgCard ∧
      runJvmRes m3uiBaseHooks 700 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 0),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .null), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 131076)] {}
          { m3txExecHeap fgCard with localTextStyleColor := m3csColorUnspecified }) = some (.unit, endStTextCard) ∧
      endStTextCard.heap.lastBasicTextColor = some fgCard ∧
      wcagAAMeets (composeColorToRgba fgCard) (composeColorToRgba bgCard) fontSizeSp isBold = true ∧
      -- Default ElevatedCard -> Text
      runJvmRes m3uiCardWrapHooks 320 CardKt_ElevatedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null),
          (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
          (m3uiSchemeHeap s) hp0) = some (.unit, endStElev) ∧
      endStElev.heap.lastBackgroundColor = some bgElev ∧
      endStElev.heap.providedContentColor = some fgElev ∧
      runJvmRes m3uiBaseHooks 700 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 0),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .null), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 131076)] {}
          { m3txExecHeap fgElev with localTextStyleColor := m3csColorUnspecified }) = some (.unit, endStTextElev) ∧
      endStTextElev.heap.lastBasicTextColor = some fgElev ∧
      wcagAAMeets (composeColorToRgba fgElev) (composeColorToRgba bgElev) fontSizeSp isBold = true := by
  intro s m hp0
  rcases m3_cardDefaults_and_card_color_wiring darkTheme m.primary (by cases darkTheme <;> decide) fontSizeSp isBold with
    ⟨⟨endStCard, hCardRun, _, _, hCardPCC, hCardBG, hCardWcag⟩,
     ⟨endStElev, hElevRun, _, _, hElevPCC, hElevBG, hElevWcag⟩, _⟩
  rcases m3tx_textKt_Text_defaultColorStyle_equiv txt m.onSurface with ⟨endStText, hTextRun, hTextCol⟩
  exact ⟨m.surfaceContainerHighest, m.onSurface, m.surfaceContainerLow, m.onSurface,
         endStCard, endStText, endStElev, endStText,
         hCardRun, hCardBG, hCardPCC, hTextRun, hTextCol, hCardWcag,
         hElevRun, hElevBG, hElevPCC, hTextRun, hTextCol, hElevWcag⟩

end ExternalDeps.KotlinJvmVerification
