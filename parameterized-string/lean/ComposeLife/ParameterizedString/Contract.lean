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

import Jvm.Semantics

namespace ComposeLife.ParameterizedString.Contract

/-- Exact JVM class, method, and descriptor for desktop `parameterizedStringResource`. -/
def parameterizedStringDesktopClass : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt"
def parameterizedStringResourceMethod : String := "parameterizedStringResource"
def parameterizedStringResourceDesc : String :=
  "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Ljava/lang/String;"

/-- Cross-module assume-guarantee contract for `parameterizedStringResource`:
given a non-null `ParameterizedString` and active `Composer`, resolves it deterministically
to a non-null `String` according to the verified `:parameterized-string` resolver semantics. -/
def ParameterizedStringResourceContract {Ext Heap : Type}
    (resolve : Jvm.JvmVal Ext → String)
    (invoke : Jvm.JvmVal Ext → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (ps : Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap),
    ∃ jh' hp',
      invoke ps jh hp = some (.str (resolve ps), jh', hp')

end ComposeLife.ParameterizedString.Contract
