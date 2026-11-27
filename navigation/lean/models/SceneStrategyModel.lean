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

namespace Navigation.SceneModel

/-- Pure model of `SceneStrategy.then`: short-circuiting left-biased choice. -/
def thenStrategy {E S : Type} (s1 s2 : List E → Option S) (entries : List E) : Option S :=
  match s1 entries with
  | some scene => some scene
  | none => s2 entries

/-- Pure model of a `SinglePaneScene`. -/
structure SinglePaneSceneModel (K E : Type) where
  key : K
  entry : E
  previousEntries : List E
  deriving DecidableEq, Repr, Inhabited

def SinglePaneSceneModel.entries {K E : Type} (s : SinglePaneSceneModel K E) : List E :=
  [s.entry]

/-- Pure model of `SinglePaneSceneStrategy.calculateScene` on a non-empty entry list. -/
def singlePaneCalculate {K E : Type} (contentKey : E → K) (entries : List E) :
    Option (SinglePaneSceneModel K E) :=
  match entries.getLast? with
  | none => none
  | some last => some { key := contentKey last, entry := last, previousEntries := entries.dropLast }

/-- Pure model of `calculateSceneWithSinglePaneFallback`. -/
def calculateWithFallback {E S : Type} (s : List E → Option S) (fallback : List E → S) (entries : List E) : S :=
  match s entries with
  | some scene => scene
  | none => fallback entries

/-- Pure model of `SinglePaneScene.hashCode` and `SceneState.hashCode` (both multiply each of 4 hashes by 31). -/
def scene4HashCode (h1 h2 h3 h4 : UInt32) : UInt32 :=
  h1 * 31 + h2 * 31 + h3 * 31 + h4 * 31

end Navigation.SceneModel
