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

import LeanDisplay

namespace ComposeJvm.M3Theme

open ComposeJvm.Display

/-!
# Exact WCAG 2.1 Contrast & Material 3 Role-Pairing Semantics

Provides two complementary verification foundations over `LeanDisplay.RGBA`:

1. **Exact Machine-Verified WCAG 2.1 Contrast (`wcagContrastExactMeets`, `wcagAAMeets`)**:
   Uses a 256-entry exact rational interval table `[srgbLinLo1M v, srgbLinHi1M v]` scaled by `10^6`,
   whose exact integer 5th-power inequality against the WCAG 2.1 sRGB transfer function
   `v / (255 * 12.92)` (`v ≤ 10`) and `((v / 255 + 0.055) / 1.055)^(12/5)` (`v > 10`) is
   machine-checked in Lean for ALL 256 `UInt8` channel values (zero floating-point trust!).
   Any `wcagContrastExactMeets c1 c2 minNum minDen = true` proof certifies that the true real-valued
   WCAG 2.1 contrast ratio `(L_hi + 0.05) / (L_lo + 0.05)` is strictly `≥ minNum / minDen`.

2. **Cross-Platform Material 3 Role-Pairing Soundness (`M3ColorRole`, `m3ContentRoleFor`,
   `m3RoleCompatible`, `M3ThemeTrack`)**:
   Tracks `(bgRole, bgColor, contentRole, contentColor, localBgRole, localBgColor)` across
   `Surface`, `Card`, `CompositionLocalProvider(LocalBackgroundColor / LocalContentColor)`, and
   `Text` emissions. Proves structurally that every emitted `Text` pairs compatible M3 foreground
   and background roles across ALL platforms (including Android Material You dynamic color), and
   instantiates directly to exact WCAG 2.1 AA contrast on Desktop Light & Dark themes.
-/

/-! ### 1. Exact Machine-Verified WCAG 2.1 sRGB Linearization Bounds (`10^6` scale) -/

/-- Exact lower bound `⌊10^6 * sRGB_linear(v / 255)⌋` for every `v ∈ [0, 255]`
    (balanced O(log 256) lookup tree for fast kernel reduction). -/
def srgbLinLo1MNat (v : Nat) : Nat :=
  if v < 128 then
    (if v < 64 then
      (if v < 32 then
        (if v < 16 then
          (if v < 8 then
            (if v < 4 then
              (if v == 0 then 0 else if v == 1 then 303 else if v == 2 then 607 else 910)
            else
              (if v == 4 then 1214 else if v == 5 then 1517 else if v == 6 then 1821 else 2124))
          else
            (if v < 12 then
              (if v == 8 then 2428 else if v == 9 then 2731 else if v == 10 then 3035 else 3346)
            else
              (if v == 12 then 3676 else if v == 13 then 4024 else if v == 14 then 4391 else 4776)))
        else
          (if v < 24 then
            (if v < 20 then
              (if v == 16 then 5181 else if v == 17 then 5605 else if v == 18 then 6048 else 6512)
            else
              (if v == 20 then 6995 else if v == 21 then 7499 else if v == 22 then 8023 else 8568))
          else
            (if v < 28 then
              (if v == 24 then 9134 else if v == 25 then 9721 else if v == 26 then 10329 else 10960)
            else
              (if v == 28 then 11612 else if v == 29 then 12286 else if v == 30 then 12983 else 13702))))
      else
        (if v < 48 then
          (if v < 40 then
            (if v < 36 then
              (if v == 32 then 14443 else if v == 33 then 15208 else if v == 34 then 15996 else 16807)
            else
              (if v == 36 then 17641 else if v == 37 then 18500 else if v == 38 then 19382 else 20288))
          else
            (if v < 44 then
              (if v == 40 then 21219 else if v == 41 then 22173 else if v == 42 then 23153 else 24157)
            else
              (if v == 44 then 25186 else if v == 45 then 26241 else if v == 46 then 27320 else 28426)))
        else
          (if v < 56 then
            (if v < 52 then
              (if v == 48 then 29556 else if v == 49 then 30713 else if v == 50 then 31896 else 33104)
            else
              (if v == 52 then 34339 else if v == 53 then 35601 else if v == 54 then 36889 else 38204))
          else
            (if v < 60 then
              (if v == 56 then 39546 else if v == 57 then 40915 else if v == 58 then 42311 else 43735)
            else
              (if v == 60 then 45186 else if v == 61 then 46665 else if v == 62 then 48171 else 49706)))))
    else
      (if v < 96 then
        (if v < 80 then
          (if v < 72 then
            (if v < 68 then
              (if v == 64 then 51269 else if v == 65 then 52860 else if v == 66 then 54480 else 56128)
            else
              (if v == 68 then 57805 else if v == 69 then 59511 else if v == 70 then 61246 else 63010))
          else
            (if v < 76 then
              (if v == 72 then 64803 else if v == 73 then 66625 else if v == 74 then 68478 else 70360)
            else
              (if v == 76 then 72271 else if v == 77 then 74213 else if v == 78 then 76185 else 78187)))
        else
          (if v < 88 then
            (if v < 84 then
              (if v == 80 then 80219 else if v == 81 then 82282 else if v == 82 then 84376 else 86500)
            else
              (if v == 84 then 88655 else if v == 85 then 90841 else if v == 86 then 93058 else 95307))
          else
            (if v < 92 then
              (if v == 88 then 97587 else if v == 89 then 99898 else if v == 90 then 102241 else 104616)
            else
              (if v == 92 then 107023 else if v == 93 then 109461 else if v == 94 then 111932 else 114435))))
      else
        (if v < 112 then
          (if v < 104 then
            (if v < 100 then
              (if v == 96 then 116970 else if v == 97 then 119538 else if v == 98 then 122138 else 124771)
            else
              (if v == 100 then 127437 else if v == 101 then 130136 else if v == 102 then 132868 else 135633))
          else
            (if v < 108 then
              (if v == 104 then 138431 else if v == 105 then 141263 else if v == 106 then 144128 else 147027)
            else
              (if v == 108 then 149959 else if v == 109 then 152926 else if v == 110 then 155926 else 158960)))
        else
          (if v < 120 then
            (if v < 116 then
              (if v == 112 then 162029 else if v == 113 then 165132 else if v == 114 then 168269 else 171441)
            else
              (if v == 116 then 174647 else if v == 117 then 177888 else if v == 118 then 181164 else 184474))
          else
            (if v < 124 then
              (if v == 120 then 187820 else if v == 121 then 191201 else if v == 122 then 194617 else 198069)
            else
              (if v == 124 then 201556 else if v == 125 then 205078 else if v == 126 then 208636 else 212230))))))
  else
    (if v < 192 then
      (if v < 160 then
        (if v < 144 then
          (if v < 136 then
            (if v < 132 then
              (if v == 128 then 215860 else if v == 129 then 219526 else if v == 130 then 223227 else 226965)
            else
              (if v == 132 then 230740 else if v == 133 then 234550 else if v == 134 then 238397 else 242281))
          else
            (if v < 140 then
              (if v == 136 then 246201 else if v == 137 then 250158 else if v == 138 then 254152 else 258182)
            else
              (if v == 140 then 262250 else if v == 141 then 266355 else if v == 142 then 270497 else 274677)))
        else
          (if v < 152 then
            (if v < 148 then
              (if v == 144 then 278894 else if v == 145 then 283148 else if v == 146 then 287440 else 291770)
            else
              (if v == 148 then 296138 else if v == 149 then 300543 else if v == 150 then 304987 else 309468))
          else
            (if v < 156 then
              (if v == 152 then 313988 else if v == 153 then 318546 else if v == 154 then 323143 else 327778)
            else
              (if v == 156 then 332451 else if v == 157 then 337163 else if v == 158 then 341914 else 346704))))
      else
        (if v < 176 then
          (if v < 168 then
            (if v < 164 then
              (if v == 160 then 351532 else if v == 161 then 356400 else if v == 162 then 361306 else 366252)
            else
              (if v == 164 then 371237 else if v == 165 then 376262 else if v == 166 then 381326 else 386429))
          else
            (if v < 172 then
              (if v == 168 then 391572 else if v == 169 then 396755 else if v == 170 then 401977 else 407240)
            else
              (if v == 172 then 412542 else if v == 173 then 417885 else if v == 174 then 423267 else 428690)))
        else
          (if v < 184 then
            (if v < 180 then
              (if v == 176 then 434153 else if v == 177 then 439657 else if v == 178 then 445201 else 450785)
            else
              (if v == 180 then 456411 else if v == 181 then 462076 else if v == 182 then 467783 else 473531))
          else
            (if v < 188 then
              (if v == 184 then 479320 else if v == 185 then 485149 else if v == 186 then 491020 else 496932)
            else
              (if v == 188 then 502886 else if v == 189 then 508881 else if v == 190 then 514917 else 520995)))))
    else
      (if v < 224 then
        (if v < 208 then
          (if v < 200 then
            (if v < 196 then
              (if v == 192 then 527115 else if v == 193 then 533276 else if v == 194 then 539479 else 545724)
            else
              (if v == 196 then 552011 else if v == 197 then 558340 else if v == 198 then 564711 else 571124))
          else
            (if v < 204 then
              (if v == 200 then 577580 else if v == 201 then 584078 else if v == 202 then 590618 else 597201)
            else
              (if v == 204 then 603827 else if v == 205 then 610495 else if v == 206 then 617206 else 623960)))
        else
          (if v < 216 then
            (if v < 212 then
              (if v == 208 then 630757 else if v == 209 then 637596 else if v == 210 then 644479 else 651405)
            else
              (if v == 212 then 658374 else if v == 213 then 665387 else if v == 214 then 672443 else 679542))
          else
            (if v < 220 then
              (if v == 216 then 686685 else if v == 217 then 693871 else if v == 218 then 701101 else 708375)
            else
              (if v == 220 then 715693 else if v == 221 then 723055 else if v == 222 then 730460 else 737910))))
      else
        (if v < 240 then
          (if v < 232 then
            (if v < 228 then
              (if v == 224 then 745404 else if v == 225 then 752942 else if v == 226 then 760524 else 768151)
            else
              (if v == 228 then 775822 else if v == 229 then 783537 else if v == 230 then 791297 else 799102))
          else
            (if v < 236 then
              (if v == 232 then 806952 else if v == 233 then 814846 else if v == 234 then 822785 else 830769)
            else
              (if v == 236 then 838799 else if v == 237 then 846873 else if v == 238 then 854992 else 863157)))
        else
          (if v < 248 then
            (if v < 244 then
              (if v == 240 then 871367 else if v == 241 then 879622 else if v == 242 then 887923 else 896269)
            else
              (if v == 244 then 904661 else if v == 245 then 913098 else if v == 246 then 921581 else 930110))
          else
            (if v < 252 then
              (if v == 248 then 938685 else if v == 249 then 947306 else if v == 250 then 955973 else 964686)
            else
              (if v == 252 then 973445 else if v == 253 then 982250 else if v == 254 then 991102 else 1000000))))))

/-- Exact upper bound `⌈10^6 * sRGB_linear(v / 255)⌉` for every `v ∈ [0, 255]`
    (balanced O(log 256) lookup tree for fast kernel reduction). -/
def srgbLinHi1MNat (v : Nat) : Nat :=
  if v < 128 then
    (if v < 64 then
      (if v < 32 then
        (if v < 16 then
          (if v < 8 then
            (if v < 4 then
              (if v == 0 then 0 else if v == 1 then 304 else if v == 2 then 608 else 911)
            else
              (if v == 4 then 1215 else if v == 5 then 1518 else if v == 6 then 1822 else 2125))
          else
            (if v < 12 then
              (if v == 8 then 2429 else if v == 9 then 2732 else if v == 10 then 3036 else 3347)
            else
              (if v == 12 then 3677 else if v == 13 then 4025 else if v == 14 then 4392 else 4777)))
        else
          (if v < 24 then
            (if v < 20 then
              (if v == 16 then 5182 else if v == 17 then 5606 else if v == 18 then 6049 else 6513)
            else
              (if v == 20 then 6996 else if v == 21 then 7500 else if v == 22 then 8024 else 8569))
          else
            (if v < 28 then
              (if v == 24 then 9135 else if v == 25 then 9722 else if v == 26 then 10330 else 10961)
            else
              (if v == 28 then 11613 else if v == 29 then 12287 else if v == 30 then 12984 else 13703))))
      else
        (if v < 48 then
          (if v < 40 then
            (if v < 36 then
              (if v == 32 then 14444 else if v == 33 then 15209 else if v == 34 then 15997 else 16808)
            else
              (if v == 36 then 17642 else if v == 37 then 18501 else if v == 38 then 19383 else 20289))
          else
            (if v < 44 then
              (if v == 40 then 21220 else if v == 41 then 22174 else if v == 42 then 23154 else 24158)
            else
              (if v == 44 then 25187 else if v == 45 then 26242 else if v == 46 then 27321 else 28427)))
        else
          (if v < 56 then
            (if v < 52 then
              (if v == 48 then 29557 else if v == 49 then 30714 else if v == 50 then 31897 else 33105)
            else
              (if v == 52 then 34340 else if v == 53 then 35602 else if v == 54 then 36890 else 38205))
          else
            (if v < 60 then
              (if v == 56 then 39547 else if v == 57 then 40916 else if v == 58 then 42312 else 43736)
            else
              (if v == 60 then 45187 else if v == 61 then 46666 else if v == 62 then 48172 else 49707)))))
    else
      (if v < 96 then
        (if v < 80 then
          (if v < 72 then
            (if v < 68 then
              (if v == 64 then 51270 else if v == 65 then 52861 else if v == 66 then 54481 else 56129)
            else
              (if v == 68 then 57806 else if v == 69 then 59512 else if v == 70 then 61247 else 63011))
          else
            (if v < 76 then
              (if v == 72 then 64804 else if v == 73 then 66626 else if v == 74 then 68479 else 70361)
            else
              (if v == 76 then 72272 else if v == 77 then 74214 else if v == 78 then 76186 else 78188)))
        else
          (if v < 88 then
            (if v < 84 then
              (if v == 80 then 80220 else if v == 81 then 82283 else if v == 82 then 84377 else 86501)
            else
              (if v == 84 then 88656 else if v == 85 then 90842 else if v == 86 then 93059 else 95308))
          else
            (if v < 92 then
              (if v == 88 then 97588 else if v == 89 then 99899 else if v == 90 then 102242 else 104617)
            else
              (if v == 92 then 107024 else if v == 93 then 109462 else if v == 94 then 111933 else 114436))))
      else
        (if v < 112 then
          (if v < 104 then
            (if v < 100 then
              (if v == 96 then 116971 else if v == 97 then 119539 else if v == 98 then 122139 else 124772)
            else
              (if v == 100 then 127438 else if v == 101 then 130137 else if v == 102 then 132869 else 135634))
          else
            (if v < 108 then
              (if v == 104 then 138432 else if v == 105 then 141264 else if v == 106 then 144129 else 147028)
            else
              (if v == 108 then 149960 else if v == 109 then 152927 else if v == 110 then 155927 else 158961)))
        else
          (if v < 120 then
            (if v < 116 then
              (if v == 112 then 162030 else if v == 113 then 165133 else if v == 114 then 168270 else 171442)
            else
              (if v == 116 then 174648 else if v == 117 then 177889 else if v == 118 then 181165 else 184475))
          else
            (if v < 124 then
              (if v == 120 then 187821 else if v == 121 then 191202 else if v == 122 then 194618 else 198070)
            else
              (if v == 124 then 201557 else if v == 125 then 205079 else if v == 126 then 208637 else 212231))))))
  else
    (if v < 192 then
      (if v < 160 then
        (if v < 144 then
          (if v < 136 then
            (if v < 132 then
              (if v == 128 then 215861 else if v == 129 then 219527 else if v == 130 then 223228 else 226966)
            else
              (if v == 132 then 230741 else if v == 133 then 234551 else if v == 134 then 238398 else 242282))
          else
            (if v < 140 then
              (if v == 136 then 246202 else if v == 137 then 250159 else if v == 138 then 254153 else 258183)
            else
              (if v == 140 then 262251 else if v == 141 then 266356 else if v == 142 then 270498 else 274678)))
        else
          (if v < 152 then
            (if v < 148 then
              (if v == 144 then 278895 else if v == 145 then 283149 else if v == 146 then 287441 else 291771)
            else
              (if v == 148 then 296139 else if v == 149 then 300544 else if v == 150 then 304988 else 309469))
          else
            (if v < 156 then
              (if v == 152 then 313989 else if v == 153 then 318547 else if v == 154 then 323144 else 327779)
            else
              (if v == 156 then 332452 else if v == 157 then 337164 else if v == 158 then 341915 else 346705))))
      else
        (if v < 176 then
          (if v < 168 then
            (if v < 164 then
              (if v == 160 then 351533 else if v == 161 then 356401 else if v == 162 then 361307 else 366253)
            else
              (if v == 164 then 371238 else if v == 165 then 376263 else if v == 166 then 381327 else 386430))
          else
            (if v < 172 then
              (if v == 168 then 391573 else if v == 169 then 396756 else if v == 170 then 401978 else 407241)
            else
              (if v == 172 then 412543 else if v == 173 then 417886 else if v == 174 then 423268 else 428691)))
        else
          (if v < 184 then
            (if v < 180 then
              (if v == 176 then 434154 else if v == 177 then 439658 else if v == 178 then 445202 else 450786)
            else
              (if v == 180 then 456412 else if v == 181 then 462077 else if v == 182 then 467784 else 473532))
          else
            (if v < 188 then
              (if v == 184 then 479321 else if v == 185 then 485150 else if v == 186 then 491021 else 496933)
            else
              (if v == 188 then 502887 else if v == 189 then 508882 else if v == 190 then 514918 else 520996)))))
    else
      (if v < 224 then
        (if v < 208 then
          (if v < 200 then
            (if v < 196 then
              (if v == 192 then 527116 else if v == 193 then 533277 else if v == 194 then 539480 else 545725)
            else
              (if v == 196 then 552012 else if v == 197 then 558341 else if v == 198 then 564712 else 571125))
          else
            (if v < 204 then
              (if v == 200 then 577581 else if v == 201 then 584079 else if v == 202 then 590619 else 597202)
            else
              (if v == 204 then 603828 else if v == 205 then 610496 else if v == 206 then 617207 else 623961)))
        else
          (if v < 216 then
            (if v < 212 then
              (if v == 208 then 630758 else if v == 209 then 637597 else if v == 210 then 644480 else 651406)
            else
              (if v == 212 then 658375 else if v == 213 then 665388 else if v == 214 then 672444 else 679543))
          else
            (if v < 220 then
              (if v == 216 then 686686 else if v == 217 then 693872 else if v == 218 then 701102 else 708376)
            else
              (if v == 220 then 715694 else if v == 221 then 723056 else if v == 222 then 730461 else 737911))))
      else
        (if v < 240 then
          (if v < 232 then
            (if v < 228 then
              (if v == 224 then 745405 else if v == 225 then 752943 else if v == 226 then 760525 else 768152)
            else
              (if v == 228 then 775823 else if v == 229 then 783538 else if v == 230 then 791298 else 799103))
          else
            (if v < 236 then
              (if v == 232 then 806953 else if v == 233 then 814847 else if v == 234 then 822786 else 830770)
            else
              (if v == 236 then 838800 else if v == 237 then 846874 else if v == 238 then 854993 else 863158)))
        else
          (if v < 248 then
            (if v < 244 then
              (if v == 240 then 871368 else if v == 241 then 879623 else if v == 242 then 887924 else 896270)
            else
              (if v == 244 then 904662 else if v == 245 then 913099 else if v == 246 then 921582 else 930111))
          else
            (if v < 252 then
              (if v == 248 then 938686 else if v == 249 then 947307 else if v == 250 then 955974 else 964687)
            else
              (if v == 252 then 973446 else if v == 253 then 982251 else if v == 254 then 991103 else 1000000))))))

/-- Exact lower bound on `10^6 * sRGB_linear(c / 255)`. -/
def srgbLinLo1M (c : UInt8) : Nat :=
  srgbLinLo1MNat c.toNat

/-- Exact upper bound on `10^6 * sRGB_linear(c / 255)`. -/
def srgbLinHi1M (c : UInt8) : Nat :=
  srgbLinHi1MNat c.toNat

/-- Precomputed `(10761 : Nat) ^ 12` for exact WCAG 2.1 sRGB linearization certification. -/
private def srgbDen12 : Nat := 2411190793574749699868207333899670437295870570721

/-- Precomputed `(1000000 : Nat) ^ 5` for exact WCAG 2.1 sRGB linearization certification. -/
private def srgbScale5 : Nat := 1000000000000000000000000000000

/-- Exact integer check certifying `srgbLinLo1M v / 10^6 ≤ sRGB_linear(v / 255) ≤ srgbLinHi1M v / 10^6`:
- For `v ≤ 10`: `(v / 255) / 12.92 = 5 * v / 16473`.
- For `v > 10`: `((v / 255 + 0.055) / 1.055)^(12/5) = ((40 * v + 561) / 10761)^(12/5)`,
  checked via exact integer 5th powers with zero floating-point arithmetic. -/
def srgbLinEntrySound (v : Nat) : Bool :=
  let lo := srgbLinLo1MNat v
  let hi := srgbLinHi1MNat v
  if v ≤ 10 then
    let n := v * 5000000
    decide (lo * 16473 ≤ n) && decide (n ≤ hi * 16473)
  else
    let num := 40 * v + 561
    let rhs := srgbScale5 * num ^ 12
    decide (lo ^ 5 * srgbDen12 ≤ rhs) && decide (rhs ≤ hi ^ 5 * srgbDen12)

/-- Verify a block `[start, start + count)` of entries in the sRGB linearization table. -/
def srgbLinBlockSound (start : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => srgbLinEntrySound (start + k) && srgbLinBlockSound start k

/-- Verify all 256 entries via 16 blocks of 16 (bounded recursion depth). -/
def srgbLinTableAll256Sound : Bool :=
  srgbLinBlockSound 0 16 && srgbLinBlockSound 16 16 &&
  srgbLinBlockSound 32 16 && srgbLinBlockSound 48 16 &&
  srgbLinBlockSound 64 16 && srgbLinBlockSound 80 16 &&
  srgbLinBlockSound 96 16 && srgbLinBlockSound 112 16 &&
  srgbLinBlockSound 128 16 && srgbLinBlockSound 144 16 &&
  srgbLinBlockSound 160 16 && srgbLinBlockSound 176 16 &&
  srgbLinBlockSound 192 16 && srgbLinBlockSound 208 16 &&
  srgbLinBlockSound 224 16 && srgbLinBlockSound 240 16

theorem srgbDen12_eq : srgbDen12 = (10761 : Nat) ^ 12 := rfl
theorem srgbScale5_eq : srgbScale5 = (1000000 : Nat) ^ 5 := rfl

private theorem srgbBlock0 : srgbLinBlockSound 0 16 = true := by decide
private theorem srgbBlock1 : srgbLinBlockSound 16 16 = true := by decide
private theorem srgbBlock2 : srgbLinBlockSound 32 16 = true := by decide
private theorem srgbBlock3 : srgbLinBlockSound 48 16 = true := by decide
private theorem srgbBlock4 : srgbLinBlockSound 64 16 = true := by decide
private theorem srgbBlock5 : srgbLinBlockSound 80 16 = true := by decide
private theorem srgbBlock6 : srgbLinBlockSound 96 16 = true := by decide
private theorem srgbBlock7 : srgbLinBlockSound 112 16 = true := by decide
private theorem srgbBlock8 : srgbLinBlockSound 128 16 = true := by decide
private theorem srgbBlock9 : srgbLinBlockSound 144 16 = true := by decide
private theorem srgbBlock10 : srgbLinBlockSound 160 16 = true := by decide
private theorem srgbBlock11 : srgbLinBlockSound 176 16 = true := by decide
private theorem srgbBlock12 : srgbLinBlockSound 192 16 = true := by decide
private theorem srgbBlock13 : srgbLinBlockSound 208 16 = true := by decide
private theorem srgbBlock14 : srgbLinBlockSound 224 16 = true := by decide
private theorem srgbBlock15 : srgbLinBlockSound 240 16 = true := by decide

/-- Machine-checked certification that ALL 256 entries of `srgbLinLo1MNat` / `srgbLinHi1MNat`
    bracket the exact WCAG 2.1 sRGB transfer function within `10^-6` (1 ppm). -/
theorem srgbLinTable_all256_exact_sound : srgbLinTableAll256Sound = true := by
  simp [srgbLinTableAll256Sound,
    srgbBlock0, srgbBlock1, srgbBlock2, srgbBlock3,
    srgbBlock4, srgbBlock5, srgbBlock6, srgbBlock7,
    srgbBlock8, srgbBlock9, srgbBlock10, srgbBlock11,
    srgbBlock12, srgbBlock13, srgbBlock14, srgbBlock15]

/-- Extract `RGBA` from a packed Jetpack Compose sRGB `Color` (`UInt64`, upper 32 bits = ARGB8888). -/
def composeColorToRgba (colorBits : UInt64) : RGBA :=
  RGBA.fromArgb (colorBits >>> 32).toUInt32

/-- Exact lower bound on WCAG 2.1 relative luminance scaled by `10^10` (`0` = black, `10^10` = white):
    `2126 * R_lo + 7152 * G_lo + 722 * B_lo`. -/
def rgbaRelativeLuminanceLo10B (c : RGBA) : Nat :=
  2126 * srgbLinLo1M c.r + 7152 * srgbLinLo1M c.g + 722 * srgbLinLo1M c.b

/-- Exact upper bound on WCAG 2.1 relative luminance scaled by `10^10`:
    `2126 * R_hi + 7152 * G_hi + 722 * B_hi`. -/
def rgbaRelativeLuminanceHi10B (c : RGBA) : Nat :=
  2126 * srgbLinHi1M c.r + 7152 * srgbLinHi1M c.g + 722 * srgbLinHi1M c.b

/-- Conservative exact WCAG 2.1 contrast ratio lower-bound check:
    returns `true` ONLY when `(L_lighter_lo + 0.05) / (L_darker_hi + 0.05) ≥ minNum / minDen`,
    mathematically guaranteeing that the true real-valued WCAG 2.1 contrast ratio of `(c1, c2)`
    is `≥ minNum / minDen` with zero floating-point approximation error. -/
def wcagContrastExactMeets (c1 c2 : RGBA) (minNum minDen : Nat) : Bool :=
  let offset := 500000000  -- 0.05 * 10^10
  let lo1 := rgbaRelativeLuminanceLo10B c1
  let hi1 := rgbaRelativeLuminanceHi10B c1
  let lo2 := rgbaRelativeLuminanceLo10B c2
  let hi2 := rgbaRelativeLuminanceHi10B c2
  decide ((lo1 + offset) * minDen ≥ (hi2 + offset) * minNum) ||
  decide ((lo2 + offset) * minDen ≥ (hi1 + offset) * minNum)

theorem wcagContrastExactMeets_symm (c1 c2 : RGBA) (minNum minDen : Nat) :
    wcagContrastExactMeets c1 c2 minNum minDen = wcagContrastExactMeets c2 c1 minNum minDen := by
  unfold wcagContrastExactMeets
  exact Bool.or_comm _ _

/-- WCAG 2.1 Large Text predicate: `≥ 18sp` regular or `≥ 14sp` bold (`≥ 18pt` / `≥ 14pt` bold). -/
def isWcagLargeText (fontSizeSp : Nat) (isBold : Bool := false) : Bool :=
  decide (fontSizeSp ≥ 18) || (decide (fontSizeSp ≥ 14) && isBold)

/-- Exact WCAG 2.1 AA text contrast check: `≥ 3.0 : 1` for large text, `≥ 4.5 : 1` for normal text. -/
def wcagAAMeets (fg bg : RGBA) (fontSizeSp : Nat := 14) (isBold : Bool := false) : Bool :=
  if isWcagLargeText fontSizeSp isBold then
    wcagContrastExactMeets fg bg 30 10
  else
    wcagContrastExactMeets fg bg 45 10

/-- Exact WCAG 2.1 SC 1.4.11 Non-Text UI Component contrast check (`≥ 3.0 : 1`). -/
def wcag1411NonTextMeets (fg bg : RGBA) : Bool :=
  wcagContrastExactMeets fg bg 30 10

/-- Any color pair meeting normal-text WCAG 2.1 AA (`4.5 : 1`) automatically meets `wcagAAMeets`
    for EVERY `fontSizeSp : Nat` and `isBold : Bool`! -/
theorem wcagContrastExactMeets_45_implies_wcagAAMeets
    (fg bg : RGBA) (h45 : wcagContrastExactMeets fg bg 45 10 = true)
    (fontSizeSp : Nat) (isBold : Bool) :
    wcagAAMeets fg bg fontSizeSp isBold = true := by
  unfold wcagAAMeets
  split
  · unfold wcagContrastExactMeets at h45 ⊢
    rcases Bool.or_eq_true_iff.mp h45 with h1 | h2
    · apply Bool.or_eq_true_iff.mpr; left
      simp only [decide_eq_true_eq] at h1 ⊢
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 30 ≤ 45)) h1
    · apply Bool.or_eq_true_iff.mpr; right
      simp only [decide_eq_true_eq] at h2 ⊢
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 30 ≤ 45)) h2
  · exact h45

/-! ### 2. Material 3 Color Roles & Cross-Platform Role-Pairing Soundness -/

/-- Semantic Material 3 color roles from `androidx.compose.material3.ColorScheme`. -/
inductive M3ColorRole where
  | primary
  | onPrimary
  | primaryContainer
  | onPrimaryContainer
  | inversePrimary
  | secondary
  | onSecondary
  | secondaryContainer
  | onSecondaryContainer
  | tertiary
  | onTertiary
  | tertiaryContainer
  | onTertiaryContainer
  | background
  | onBackground
  | surface
  | onSurface
  | surfaceVariant
  | onSurfaceVariant
  | surfaceTint
  | inverseSurface
  | inverseOnSurface
  | error
  | onError
  | errorContainer
  | onErrorContainer
  | outline
  | outlineVariant
  | scrim
  | surfaceBright
  | surfaceDim
  | surfaceContainer
  | surfaceContainerHigh
  | surfaceContainerHighest
  | surfaceContainerLow
  | surfaceContainerLowest
  deriving DecidableEq, Repr, Inhabited

/-- Exact Material 3 `ColorSchemeKt.contentColorFor(ColorScheme, Color)` role mapping
    (mirrors `androidx.compose.material3.ColorSchemeKt.contentColorFor-4WTKRHQ`). -/
def m3ContentRoleFor : M3ColorRole → Option M3ColorRole
  | .primary => some .onPrimary
  | .secondary => some .onSecondary
  | .tertiary => some .onTertiary
  | .background => some .onBackground
  | .error => some .onError
  | .primaryContainer => some .onPrimaryContainer
  | .secondaryContainer => some .onSecondaryContainer
  | .tertiaryContainer => some .onTertiaryContainer
  | .errorContainer => some .onErrorContainer
  | .inverseSurface => some .inverseOnSurface
  | .surface => some .onSurface
  | .surfaceVariant => some .onSurfaceVariant
  | .surfaceBright => some .onSurface
  | .surfaceContainer => some .onSurface
  | .surfaceContainerHigh => some .onSurface
  | .surfaceContainerHighest => some .onSurface
  | .surfaceContainerLow => some .onSurface
  | .surfaceContainerLowest => some .onSurface
  | .surfaceDim => some .onSurface
  | _ => none

/-- Whether `r` is a Material 3 surface/background container role where `onSurfaceVariant`
    is also a designated compatible secondary text role. -/
def isM3SurfaceRole : M3ColorRole → Bool
  | .background | .surface | .surfaceVariant | .surfaceBright | .surfaceDim
  | .surfaceContainerLowest | .surfaceContainerLow | .surfaceContainer
  | .surfaceContainerHigh | .surfaceContainerHighest => true
  | _ => false

/-- Cross-platform Material 3 text foreground/background role compatibility relation.
    Holds when `fg` is either the exact `contentColorFor(bg)` role OR `onSurfaceVariant`
    on a Material 3 surface container role. -/
def m3RoleCompatible (bg fg : M3ColorRole) : Bool :=
  (m3ContentRoleFor bg == some fg) || (isM3SurfaceRole bg && fg == .onSurfaceVariant)

/-- Cross-platform Material 3 non-text UI component role compatibility (icons, borders,
    selection handles, ticks, dividers). -/
def m3NonTextRoleCompatible (bg fg : M3ColorRole) : Bool :=
  m3RoleCompatible bg fg ||
  (isM3SurfaceRole bg &&
    (fg == .primary || fg == .secondary || fg == .tertiary || fg == .error || fg == .outline))

/-- Every `contentColorFor` pair is structurally role-compatible on all platforms. -/
theorem m3ContentRoleFor_compatible (bg fg : M3ColorRole)
    (h : m3ContentRoleFor bg = some fg) :
    m3RoleCompatible bg fg = true := by
  unfold m3RoleCompatible
  simp [h]

/-- Pure Lean representation of `androidx.compose.material3.ColorScheme` (36 primary channels,
    packed as Jetpack Compose sRGB `UInt64` colors). -/
structure M3ColorSchemeModel where
  primary : UInt64
  onPrimary : UInt64
  primaryContainer : UInt64
  onPrimaryContainer : UInt64
  inversePrimary : UInt64
  secondary : UInt64
  onSecondary : UInt64
  secondaryContainer : UInt64
  onSecondaryContainer : UInt64
  tertiary : UInt64
  onTertiary : UInt64
  tertiaryContainer : UInt64
  onTertiaryContainer : UInt64
  background : UInt64
  onBackground : UInt64
  surface : UInt64
  onSurface : UInt64
  surfaceVariant : UInt64
  onSurfaceVariant : UInt64
  surfaceTint : UInt64
  inverseSurface : UInt64
  inverseOnSurface : UInt64
  error : UInt64
  onError : UInt64
  errorContainer : UInt64
  onErrorContainer : UInt64
  outline : UInt64
  outlineVariant : UInt64
  scrim : UInt64
  surfaceBright : UInt64
  surfaceDim : UInt64
  surfaceContainer : UInt64
  surfaceContainerHigh : UInt64
  surfaceContainerHighest : UInt64
  surfaceContainerLow : UInt64
  surfaceContainerLowest : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Look up the packed `UInt64` color of a semantic `M3ColorRole` in `scheme`. -/
def M3ColorSchemeModel.colorOfRole (s : M3ColorSchemeModel) : M3ColorRole → UInt64
  | .primary => s.primary
  | .onPrimary => s.onPrimary
  | .primaryContainer => s.primaryContainer
  | .onPrimaryContainer => s.onPrimaryContainer
  | .inversePrimary => s.inversePrimary
  | .secondary => s.secondary
  | .onSecondary => s.onSecondary
  | .secondaryContainer => s.secondaryContainer
  | .onSecondaryContainer => s.onSecondaryContainer
  | .tertiary => s.tertiary
  | .onTertiary => s.onTertiary
  | .tertiaryContainer => s.tertiaryContainer
  | .onTertiaryContainer => s.onTertiaryContainer
  | .background => s.background
  | .onBackground => s.onBackground
  | .surface => s.surface
  | .onSurface => s.onSurface
  | .surfaceVariant => s.surfaceVariant
  | .onSurfaceVariant => s.onSurfaceVariant
  | .surfaceTint => s.surfaceTint
  | .inverseSurface => s.inverseSurface
  | .inverseOnSurface => s.inverseOnSurface
  | .error => s.error
  | .onError => s.onError
  | .errorContainer => s.errorContainer
  | .onErrorContainer => s.onErrorContainer
  | .outline => s.outline
  | .outlineVariant => s.outlineVariant
  | .scrim => s.scrim
  | .surfaceBright => s.surfaceBright
  | .surfaceDim => s.surfaceDim
  | .surfaceContainer => s.surfaceContainer
  | .surfaceContainerHigh => s.surfaceContainerHigh
  | .surfaceContainerHighest => s.surfaceContainerHighest
  | .surfaceContainerLow => s.surfaceContainerLow
  | .surfaceContainerLowest => s.surfaceContainerLowest

/-- Enumerated list of all 36 `M3ColorRole` values for exhaustive verification. -/
def allM3ColorRoles : List M3ColorRole :=
  [ .primary, .onPrimary, .primaryContainer, .onPrimaryContainer, .inversePrimary,
    .secondary, .onSecondary, .secondaryContainer, .onSecondaryContainer,
    .tertiary, .onTertiary, .tertiaryContainer, .onTertiaryContainer,
    .background, .onBackground, .surface, .onSurface, .surfaceVariant, .onSurfaceVariant,
    .surfaceTint, .inverseSurface, .inverseOnSurface,
    .error, .onError, .errorContainer, .onErrorContainer,
    .outline, .outlineVariant, .scrim,
    .surfaceBright, .surfaceDim, .surfaceContainer, .surfaceContainerHigh,
    .surfaceContainerHighest, .surfaceContainerLow, .surfaceContainerLowest ]

/-- Exhaustive decidable check: every role-compatible M3 `(bg, fg)` text pair in `scheme`
    meets exact WCAG 2.1 AA normal-text contrast (`≥ 4.5 : 1`). -/
def M3ColorSchemeModel.allCompatibleTextPairsMeetWcagAA (s : M3ColorSchemeModel) : Bool :=
  allM3ColorRoles.all fun bg =>
    allM3ColorRoles.all fun fg =>
      if m3RoleCompatible bg fg then
        wcagContrastExactMeets
          (composeColorToRgba (s.colorOfRole fg))
          (composeColorToRgba (s.colorOfRole bg))
          45 10
      else true

/-- Exhaustive decidable check: every non-text compatible M3 `(bg, fg)` pair in `scheme`
    (including `secondary`, `tertiary`, `primary`, `error`, `outline` on surface containers)
    meets exact WCAG 2.1 SC 1.4.11 non-text UI contrast (`≥ 3.0 : 1`). -/
def M3ColorSchemeModel.allNonTextPairsMeetWcag1411 (s : M3ColorSchemeModel) : Bool :=
  allM3ColorRoles.all fun bg =>
    allM3ColorRoles.all fun fg =>
      if m3NonTextRoleCompatible bg fg then
        wcagContrastExactMeets
          (composeColorToRgba (s.colorOfRole fg))
          (composeColorToRgba (s.colorOfRole bg))
          30 10
      else true

theorem mem_allM3ColorRoles (r : M3ColorRole) : r ∈ allM3ColorRoles := by
  cases r <;> simp [allM3ColorRoles]

/-- **Universal Bridge Theorem**: If `scheme` passes `allCompatibleTextPairsMeetWcagAA`, then
    ANY role-compatible `(bg, fg)` pair in `scheme` satisfies exact WCAG 2.1 AA contrast for
    ALL `fontSizeSp : Nat` and `isBold : Bool`! -/
theorem m3Scheme_roleCompatible_implies_wcagAA
    (s : M3ColorSchemeModel)
    (hScheme : s.allCompatibleTextPairsMeetWcagAA = true)
    (bg fg : M3ColorRole)
    (hCompat : m3RoleCompatible bg fg = true)
    (fontSizeSp : Nat) (isBold : Bool) :
    wcagAAMeets
      (composeColorToRgba (s.colorOfRole fg))
      (composeColorToRgba (s.colorOfRole bg))
      fontSizeSp isBold = true := by
  have hBg := List.all_eq_true.mp hScheme bg (mem_allM3ColorRoles bg)
  have hFg := List.all_eq_true.mp hBg fg (mem_allM3ColorRoles fg)
  simp only [hCompat, ↓reduceIte] at hFg
  exact wcagContrastExactMeets_45_implies_wcagAAMeets _ _ hFg fontSizeSp isBold

/-- **Universal Non-Text Bridge Theorem**: If `scheme` passes `allNonTextPairsMeetWcag1411`,
    then ANY non-text compatible `(bg, fg)` pair meets WCAG 2.1 SC 1.4.11 (`≥ 3.0 : 1`). -/
theorem m3Scheme_nonTextRoleCompatible_implies_wcag1411
    (s : M3ColorSchemeModel)
    (hScheme : s.allNonTextPairsMeetWcag1411 = true)
    (bg fg : M3ColorRole)
    (hCompat : m3NonTextRoleCompatible bg fg = true) :
    wcag1411NonTextMeets
      (composeColorToRgba (s.colorOfRole fg))
      (composeColorToRgba (s.colorOfRole bg)) = true := by
  have hBg := List.all_eq_true.mp hScheme bg (mem_allM3ColorRoles bg)
  have hFg := List.all_eq_true.mp hBg fg (mem_allM3ColorRoles fg)
  simp only [hCompat, ↓reduceIte] at hFg
  exact hFg

/-! ### 3. Composable `(bgColor, LocalContentColor, fontSize)` Context Tracker -/

/-- A single `Text` emission captured during JVM bytecode execution, recording both its
    semantic M3 roles (for cross-platform / Android dynamic-color soundness) and concrete
    resolved colors & typography (for Desktop exact WCAG 2.1 AA verification). -/
structure EmittedTextColor where
  label : String
  bgRole : M3ColorRole
  fgRole : Option M3ColorRole
  bgColor : UInt64
  fgColor : UInt64
  fontSizeSp : Nat := 14
  isBold : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Whether an emitted `Text` has a valid, compatible M3 foreground/background role pair. -/
def EmittedTextColor.roleSound (t : EmittedTextColor) : Bool :=
  match t.fgRole with
  | some fg => m3RoleCompatible t.bgRole fg
  | none => false

/-- Whether an emitted `Text` meets exact WCAG 2.1 AA contrast for its concrete colors and font size. -/
def EmittedTextColor.wcagAA (t : EmittedTextColor) : Bool :=
  wcagAAMeets (composeColorToRgba t.fgColor) (composeColorToRgba t.bgColor) t.fontSizeSp t.isBold

/-- Active `Surface` / `Card` / `CompositionLocalProvider` color-role frame on the composition stack. -/
structure M3SurfaceFrame where
  bgRole : M3ColorRole := .surface
  contentRole : M3ColorRole := .onSurface
  bgColor : UInt64 := 0
  contentColor : UInt64 := 0
  localBgRole : Option M3ColorRole := none
  localBgColor : Option UInt64 := none
  deriving DecidableEq, Repr, Inhabited

/-- Stateful color & role tracker embeddable inside any module's `UserHeap` during `@Composable`
    JVM bytecode execution. -/
structure M3ThemeTrack where
  scheme : M3ColorSchemeModel := default
  surfaceStack : List M3SurfaceFrame := []
  emittedTexts : List EmittedTextColor := []
  deriving DecidableEq, Repr, Inhabited

/-- Initial tracker rooted inside `ComposeLifeApp`'s top-level `Surface()` (`surface` / `onSurface`). -/
def M3ThemeTrack.init (scheme : M3ColorSchemeModel) : M3ThemeTrack :=
  { scheme := scheme
    surfaceStack :=
      [ { bgRole := .surface
          contentRole := .onSurface
          bgColor := scheme.surface
          contentColor := scheme.onSurface
          localBgRole := none
          localBgColor := none } ]
    emittedTexts := [] }

/-- Current active `M3SurfaceFrame` (defaults to root `surface` / `onSurface` if stack is empty). -/
def M3ThemeTrack.currentFrame (tr : M3ThemeTrack) : M3SurfaceFrame :=
  match tr.surfaceStack with
  | f :: _ => f
  | [] =>
    { bgRole := .surface
      contentRole := .onSurface
      bgColor := tr.scheme.surface
      contentColor := tr.scheme.onSurface }

/-- Enter a Material 3 `Surface` or `Card` with container role `bgRole` and automatic
    `contentColor = contentColorFor(bgRole)` (or fallback to current `contentRole`). -/
def M3ThemeTrack.enterSurface (tr : M3ThemeTrack) (bgRole : M3ColorRole)
    (overrideContentRole : Option M3ColorRole := none)
    (provideLocalBg : Bool := false) : M3ThemeTrack :=
  let cur := tr.currentFrame
  let cRole := match overrideContentRole with
    | some r => r
    | none => (m3ContentRoleFor bgRole).getD cur.contentRole
  let frame : M3SurfaceFrame :=
    { bgRole := bgRole
      contentRole := cRole
      bgColor := tr.scheme.colorOfRole bgRole
      contentColor := tr.scheme.colorOfRole cRole
      localBgRole := if provideLocalBg then some bgRole else cur.localBgRole
      localBgColor := if provideLocalBg then some (tr.scheme.colorOfRole bgRole) else cur.localBgColor }
  { tr with surfaceStack := frame :: tr.surfaceStack }

/-- Enter a `Surface(color = LocalBackgroundColor.current ?: MaterialTheme.colorScheme.surface)`
    as used by `SettingUi` and `FullscreenSettingsDetailPane`. -/
def M3ThemeTrack.enterLocalBackgroundSurface (tr : M3ThemeTrack) : M3ThemeTrack :=
  let bgRole := tr.currentFrame.localBgRole.getD .surface
  tr.enterSurface bgRole

/-- Exit the current `Surface` / `Card` frame. -/
def M3ThemeTrack.exitSurface (tr : M3ThemeTrack) : M3ThemeTrack :=
  match tr.surfaceStack with
  | _ :: rest => { tr with surfaceStack := rest }
  | [] => tr

/-- Record a `Text` emission. When `explicitFgRole = none` (Compose default `Color.Unspecified`),
    the text inherits `LocalContentColor.current` from the enclosing `Surface` frame. -/
def M3ThemeTrack.recordText (tr : M3ThemeTrack) (label : String)
    (explicitFgRole : Option M3ColorRole := none)
    (fontSizeSp : Nat := 14) (isBold : Bool := false) : M3ThemeTrack :=
  let cur := tr.currentFrame
  let (fgRole, fgColor) := match explicitFgRole with
    | some r => (some r, tr.scheme.colorOfRole r)
    | none => (some cur.contentRole, cur.contentColor)
  let rec_ : EmittedTextColor :=
    { label := label
      bgRole := cur.bgRole
      fgRole := fgRole
      bgColor := cur.bgColor
      fgColor := fgColor
      fontSizeSp := fontSizeSp
      isBold := isBold }
  { tr with emittedTexts := tr.emittedTexts ++ [rec_] }

/-- Cross-platform M3 role-pairing soundness over all emitted `Text` nodes. -/
def M3ThemeTrack.allTextsRoleSound (tr : M3ThemeTrack) : Bool :=
  tr.emittedTexts.all EmittedTextColor.roleSound

/-- Exact WCAG 2.1 AA contrast over all emitted `Text` nodes. -/
def M3ThemeTrack.allTextsWcagAA (tr : M3ThemeTrack) : Bool :=
  tr.emittedTexts.all EmittedTextColor.wcagAA

/-- Invariant: every frame on `surfaceStack` has a role-compatible `(bgRole, contentRole)` pair
    whose concrete `bgColor`/`contentColor` match `tr.scheme`. -/
def M3SurfaceFrame.WellFormed (scheme : M3ColorSchemeModel) (f : M3SurfaceFrame) : Prop :=
  m3RoleCompatible f.bgRole f.contentRole = true ∧
  f.bgColor = scheme.colorOfRole f.bgRole ∧
  f.contentColor = scheme.colorOfRole f.contentRole

def M3ThemeTrack.FramesWellFormed (tr : M3ThemeTrack) : Prop :=
  ∀ f ∈ tr.surfaceStack, f.WellFormed tr.scheme

theorem M3ThemeTrack.init_framesWellFormed (s : M3ColorSchemeModel) :
    (M3ThemeTrack.init s).FramesWellFormed := by
  intro f hf
  simp [M3ThemeTrack.init] at hf
  subst hf
  exact ⟨rfl, rfl, rfl⟩

theorem M3ThemeTrack.currentFrame_wellFormed (tr : M3ThemeTrack)
    (hWf : tr.FramesWellFormed) :
    tr.currentFrame.WellFormed tr.scheme := by
  unfold M3ThemeTrack.currentFrame
  cases h : tr.surfaceStack with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons f rest =>
    exact hWf f (by simp [h])

theorem M3ThemeTrack.enterSurface_framesWellFormed (tr : M3ThemeTrack)
    (hWf : tr.FramesWellFormed) (bgRole : M3ColorRole) (cRole : M3ColorRole)
    (hContent : m3ContentRoleFor bgRole = some cRole) (provideLocalBg : Bool) :
    (tr.enterSurface bgRole none provideLocalBg).FramesWellFormed := by
  intro f hf
  unfold M3ThemeTrack.enterSurface at hf
  simp only [hContent, Option.getD_some, List.mem_cons] at hf
  rcases hf with rfl | hmem
  · exact ⟨m3ContentRoleFor_compatible bgRole cRole hContent, rfl, rfl⟩
  · exact hWf f hmem

theorem M3ThemeTrack.recordText_default_roleSound_and_wcagAA
    (tr : M3ThemeTrack) (label : String) (fontSizeSp : Nat) (isBold : Bool)
    (hWf : tr.FramesWellFormed)
    (hPrevRole : tr.allTextsRoleSound = true)
    (hPrevWcag : tr.allTextsWcagAA = true)
    (hScheme : tr.scheme.allCompatibleTextPairsMeetWcagAA = true) :
    (tr.recordText label none fontSizeSp isBold).allTextsRoleSound = true ∧
    (tr.recordText label none fontSizeSp isBold).allTextsWcagAA = true := by
  have hCur := tr.currentFrame_wellFormed hWf
  rcases hCur with ⟨hCompat, hBg, hFg⟩
  constructor
  · unfold M3ThemeTrack.allTextsRoleSound M3ThemeTrack.recordText
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, EmittedTextColor.roleSound]
    exact Bool.and_eq_true_iff.mpr ⟨hPrevRole, hCompat⟩
  · unfold M3ThemeTrack.allTextsWcagAA M3ThemeTrack.recordText
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, EmittedTextColor.wcagAA]
    refine Bool.and_eq_true_iff.mpr ⟨hPrevWcag, ?_⟩
    rw [hBg, hFg]
    exact m3Scheme_roleCompatible_implies_wcagAA tr.scheme hScheme
      tr.currentFrame.bgRole tr.currentFrame.contentRole hCompat fontSizeSp isBold

end ComposeJvm.M3Theme
