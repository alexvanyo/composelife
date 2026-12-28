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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` Coil Image-Loading DI & Fetcher

Covers all 45 lifted JVM programs across 12 classes:
1. `ImageBitmapExtensions_nonAndroidKt` (1 method: `asCoilBitmapImage`)
2. `CellsFetcher` (3 methods: `<init>`, `fetch`, `<clinit>`)
3. `CellsFetcher$Factory` (4 methods: `<init>`, `create`, `create` bridge, `<clinit>`)
4. `CellsFetcher$Factory$MetroFactory` & `$Companion` (11 methods)
5. `CellsImageLoadingBindings` & `$Companion` (5 methods)
6. `CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory`
   & `$Companion` (10 methods)
7. `CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory`
   & `$Companion` (10 methods)
8. `metro/hints/ComAlexvanyoComposelifeUiCellsDiCellsImageLoadingBindingsDev_zacsweers_metro_AppScopeKt`
   (1 method: throws `IllegalStateException("Never called")`)

Proves:
- `ImageBitmap.asCoilBitmapImage` preserves bitmap pixel dimensions `(w, h)` through Skia conversion.
- `CellsFetcher.fetch` computes exact pixel dimensions `(roundToInt(scale * w), roundToInt(scale * h))`,
  invokes `CanvasNonInteractableCellsKt.drawCells-mJuAut0` with exact model fields, balances
  `Canvas.save()` / `Canvas.restore()`, restores `CanvasDrawScope.DrawParams` to its original state,
  and returns `ImageFetchResult(image, isSampled = false, DataSource.MEMORY)` via lifted
  `asCoilBitmapImage`.
- `CellsFetcher$Factory` and its Metro DI factory chain instantiate `CellsFetcher` wrapping the
  supplied `CellsCoilModel`.
- `CellsImageLoadingBindings` and both Metro DI provider factories wire `CellsCoilModel::class` with
  the provided `CellsFetcher$Factory` into `FetcherFactoryWithType` and `CellsKeyer` into
  `KeyerWithType`.
- The Metro `AppScope` hint method throws `IllegalStateException("Never called")`.
-/

private abbrev ildClsCellsCoilModel : String :=
  "com/alexvanyo/composelife/ui/cells/CellsCoilModel"
private abbrev ildClsCellsFetcher : String :=
  "com/alexvanyo/composelife/ui/cells/CellsFetcher"
private abbrev ildClsCellsFetcherFactory : String :=
  "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory"
private abbrev ildClsCellsFetcherFactoryMF : String :=
  "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory"
private abbrev ildClsCellsFetcherFactoryMFComp : String :=
  "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory$Companion"
private abbrev ildClsCellsKeyer : String :=
  "com/alexvanyo/composelife/ui/cells/CellsKeyer"
private abbrev ildClsBindings : String :=
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings"
private abbrev ildClsBindingsComp : String :=
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion"
private abbrev ildClsProvFetcherMF : String :=
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory"
private abbrev ildClsProvFetcherMFComp : String :=
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory$Companion"
private abbrev ildClsProvKeyerMF : String :=
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory"
private abbrev ildClsProvKeyerMFComp : String :=
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory$Companion"
private abbrev ildClsFetcherFactoryWithType : String :=
  "com/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType"
private abbrev ildClsKeyerWithType : String :=
  "com/alexvanyo/composelife/imageloader/di/KeyerWithType"
private abbrev ildClsCanvasDrawScope : String :=
  "androidx/compose/ui/graphics/drawscope/CanvasDrawScope"
private abbrev ildClsDrawParams : String :=
  "androidx/compose/ui/graphics/drawscope/CanvasDrawScope$DrawParams"
private abbrev ildClsImageFetchResult : String :=
  "coil3/fetch/ImageFetchResult"
private abbrev ildClsIllegalState : String :=
  "java/lang/IllegalStateException"

/-- What a mocked `dev.zacsweers.metro.Provider` yields when invoked. -/
inductive IldProviderYield where
  | heapObj (addr : Nat)
  deriving Repr, Inhabited

/-- Compact domain extension for image-loading DI & fetcher proofs (no `DecidableEq`). -/
inductive IldExt where
  | cellState (id : Nat)
  | density (id : Nat)
  | layoutDir (id : Nat)
  | intRect (w h : UInt32)
  | shape (id : Nat)
  | imageBitmap (w h : UInt32)
  | skiaBitmap (w h : UInt32)
  | coilBitmapImage (w h : UInt32)
  | canvas (id : Nat)
  | dataSourceMemory
  | coilOptions (id : Nat)
  | imageLoader (id : Nat)
  | kClass (cls : String)
  | provider (target : IldProviderYield)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

abbrev IldVal := Jvm.JvmVal IldExt

/-- Recorded invocation of `CanvasNonInteractableCellsKt.drawCells-mJuAut0`. -/
structure IldDrawRecord where
  cellStateId : Nat
  aliveColor : UInt64
  deadColor : UInt64
  cwWidth : UInt32
  cwHeight : UInt32
  scaledPixelSize : Float32
  shapeId : Nat
  deriving Repr, Inhabited

/-- Domain heap tracking Canvas save/restore balance, drawCalls, and rounding oracle. -/
structure IldHeap where
  roundToIntFn : Float32 → UInt32 := fun f => f.toBits
  canvasSaves : Nat := 0
  canvasRestores : Nat := 0
  drawRecords : List IldDrawRecord := []
  deriving Inhabited

abbrev IldState := Jvm.JvmState IldExt IldHeap

def initIldState (slots : List (Nat × IldVal))
    (hp : IldHeap := {}) (jh : Jvm.JvmHeap IldExt := {}) : IldState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Specification of a `CellsCoilModel` instance for `CellsFetcher.fetch` verification. -/
structure IldModelSpec where
  cellStateId : Nat
  densityId : Nat
  layoutDirId : Nat
  aliveColor : UInt64
  deadColor : UInt64
  cwWidth : UInt32
  cwHeight : UInt32
  scaledPixelSize : Float32
  shapeId : Nat

def ildModelFields (m : IldModelSpec) : List (String × IldVal) :=
  [("cellState", .ext (.cellState m.cellStateId)),
   ("density", .ext (.density m.densityId)),
   ("layoutDirection", .ext (.layoutDir m.layoutDirId)),
   ("aliveColor", .i64 m.aliveColor),
   ("deadColor", .i64 m.deadColor),
   ("cellWindow", .ext (.intRect m.cwWidth m.cwHeight)),
   ("scaledCellPixelSize", .f32 m.scaledPixelSize),
   ("shape", .ext (.shape m.shapeId))]

private def ildIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "coil3/fetch/Fetcher" => subCls == ildClsCellsFetcher
  | "coil3/fetch/Fetcher$Factory" => subCls == ildClsCellsFetcherFactory
  | "coil3/key/Keyer" => subCls == ildClsCellsKeyer
  | "androidx/compose/ui/graphics/drawscope/DrawScope" => subCls == ildClsCanvasDrawScope
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ildCheckCast (cls : String) (v : IldVal) : Option IldVal :=
  match cls with
  | "coil3/Image" =>
    match v with
    | .ext (.coilBitmapImage _ _) => some v
    | _ => none
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ildMkHooks
    (runInvokeSpecial : IldState → String → String → String →
      Option (Option IldState ⊕ Option IldVal) := fun _ _ _ _ => none)
    (runInvokeStatic : IldState → String → String → String →
      Option (Option IldState ⊕ Option IldVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : IldState → String → String → String →
      Option (Option IldState ⊕ Option IldVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks IldExt IldHeap where
  isSubtypeOf := ildIsSubtypeOf
  checkCast := ildCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "coil3/decode/DataSource" =>
      match field with
      | "MEMORY" => some (.ext .dataSourceMemory)
      | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/CanvasDrawScope" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef scopeAddr :: rest =>
          let (paramsAddr, h1) := st.jvmHeap.allocFast (.instance ildClsDrawParams
            [("density", .ext (.density 0)),
             ("layoutDirection", .ext (.layoutDir 0)),
             ("canvas", .ext (.canvas 0)),
             ("size", .i64 0)])
          let h2 := h1.writeField scopeAddr "drawParams" (.heapRef paramsAddr)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | _, _, _ => .inr none
      | "coil3/fetch/ImageFetchResult" =>
        match method, desc, st.stack with
        | "<init>", "(Lcoil3/Image;ZLcoil3/decode/DataSource;)V",
            ds :: .i32 isSampled :: img :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance ildClsImageFetchResult
            [("image", img), ("isSampled", .i32 isSampled), ("dataSource", ds)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/reflect/KClass;Lcoil3/fetch/Fetcher$Factory;)V",
            factory :: kcls :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance ildClsFetcherFactoryWithType
            [("type", kcls), ("fetcherFactory", factory)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/imageloader/di/KeyerWithType" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/reflect/KClass;Lcoil3/key/Keyer;)V",
            keyer :: kcls :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance ildClsKeyerWithType
            [("type", kcls), ("keyer", keyer)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance ildClsIllegalState [("message", msg)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/model/CellWindow" =>
        match method, desc, st.stack with
        | "getWidth-impl", "(Landroidx/compose/ui/unit/IntRect;)I", .ext (.intRect w _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
        | "getHeight-impl", "(Landroidx/compose/ui/unit/IntRect;)I", .ext (.intRect _ h) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | _, _, _ => .inr none
      | "kotlin/math/MathKt" =>
        match method, desc, st.stack with
        | "roundToInt", "(F)I", .f32 x :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.roundToIntFn x) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/ImageBitmapKt" =>
        match method, desc, st.stack with
        | "ImageBitmap-x__-hDU$default",
            "(IIIZLandroidx/compose/ui/graphics/colorspace/ColorSpace;ILjava/lang/Object;)Landroidx/compose/ui/graphics/ImageBitmap;",
            _obj :: .i32 _mask :: _cs :: .i32 _hasAlpha :: .i32 _cfg :: .i32 h :: .i32 w :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.imageBitmap w h) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/CanvasKt" =>
        match method, desc, st.stack with
        | "Canvas", "(Landroidx/compose/ui/graphics/ImageBitmap;)Landroidx/compose/ui/graphics/Canvas;",
            .ext (.imageBitmap _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.canvas 1) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Size" =>
        match method, desc, st.stack with
        | "constructor-impl", "(J)J", .i64 packed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt" =>
        match method, desc, st.stack with
        | "drawCells-mJuAut0",
            "(Landroidx/compose/ui/graphics/drawscope/DrawScope;Lcom/alexvanyo/composelife/model/CellState;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;)V",
            .ext (.shape shId) :: .f32 scPx :: .ext (.intRect cwW cwH) ::
              .i64 deadC :: .i64 aliveC :: .ext (.cellState csId) :: .heapRef _scope :: rest =>
          let entry : IldDrawRecord :=
            { cellStateId := csId, aliveColor := aliveC, deadColor := deadC,
              cwWidth := cwW, cwHeight := cwH, scaledPixelSize := scPx, shapeId := shId }
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with drawRecords := entry :: st.heap.drawRecords }
          })
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/SkiaImageAsset_skikoKt" =>
        match method, desc, st.stack with
        | "asSkiaBitmap", "(Landroidx/compose/ui/graphics/ImageBitmap;)Lorg/jetbrains/skia/Bitmap;",
            .ext (.imageBitmap w h) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.skiaBitmap w h) :: rest })
        | _, _, _ => .inr none
      | "coil3/Image_nonAndroidKt" =>
        match method, desc, st.stack with
        | "asImage$default", "(Lorg/jetbrains/skia/Bitmap;ZILjava/lang/Object;)Lcoil3/BitmapImage;",
            _obj :: .i32 _mask :: .i32 _shareable :: .ext (.skiaBitmap w h) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.coilBitmapImage w h) :: rest })
        | _, _, _ => .inr none
      | "kotlin/jvm/internal/Reflection" =>
        match method, desc, st.stack with
        | "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
            .classRef clsName :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass clsName) :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel" =>
        match method, desc, st.stack with
        | "getScaledCellPixelSize", "()F", recv :: rest =>
          match st.jvmHeap.readField? recv "scaledCellPixelSize" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getCellWindow-wpbbTek", "()Landroidx/compose/ui/unit/IntRect;", recv :: rest =>
          match st.jvmHeap.readField? recv "cellWindow" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getDensity", "()Landroidx/compose/ui/unit/Density;", recv :: rest =>
          match st.jvmHeap.readField? recv "density" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getLayoutDirection", "()Landroidx/compose/ui/unit/LayoutDirection;", recv :: rest =>
          match st.jvmHeap.readField? recv "layoutDirection" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getCellState", "()Lcom/alexvanyo/composelife/model/CellState;", recv :: rest =>
          match st.jvmHeap.readField? recv "cellState" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getAliveColor-0d7_KjU", "()J", recv :: rest =>
          match st.jvmHeap.readField? recv "aliveColor" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getDeadColor-0d7_KjU", "()J", recv :: rest =>
          match st.jvmHeap.readField? recv "deadColor" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getShape", "()Lcom/alexvanyo/composelife/preferences/CurrentShape;", recv :: rest =>
          match st.jvmHeap.readField? recv "shape" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/CanvasDrawScope" =>
        match method, desc, st.stack with
        | "getDrawParams", "()Landroidx/compose/ui/graphics/drawscope/CanvasDrawScope$DrawParams;",
            recv :: rest =>
          match st.jvmHeap.readField? recv "drawParams" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/CanvasDrawScope$DrawParams" =>
        match method, desc, st.stack with
        | "component1", "()Landroidx/compose/ui/unit/Density;", recv :: rest =>
          match st.jvmHeap.readField? recv "density" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "component2", "()Landroidx/compose/ui/unit/LayoutDirection;", recv :: rest =>
          match st.jvmHeap.readField? recv "layoutDirection" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "component3", "()Landroidx/compose/ui/graphics/Canvas;", recv :: rest =>
          match st.jvmHeap.readField? recv "canvas" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "component4-NH-jbRc", "()J", recv :: rest =>
          match st.jvmHeap.readField? recv "size" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "setDensity", "(Landroidx/compose/ui/unit/Density;)V", v :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "density" v })
        | "setLayoutDirection", "(Landroidx/compose/ui/unit/LayoutDirection;)V", v :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "layoutDirection" v })
        | "setCanvas", "(Landroidx/compose/ui/graphics/Canvas;)V", v :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "canvas" v })
        | "setSize-uvyYCjk", "(J)V", v :: .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.writeField addr "size" v })
        | _, _, _ => .inr none
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "toString", "()Ljava/lang/String;", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/ui/graphics/Canvas" =>
      match method, desc, st.stack with
      | "save", "()V", .ext (.canvas _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with canvasSaves := st.heap.canvasSaves + 1 } })
      | "restore", "()V", .ext (.canvas _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with canvasRestores := st.heap.canvasRestores + 1 } })
      | _, _, _ => .inr none
    | "dev/zacsweers/metro/Provider" =>
      match method, desc, st.stack with
      | "invoke", "()Ljava/lang/Object;", .ext (.provider (.heapObj addr)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
      | _, _, _ => .inr none
    | _ => .inr none

private def ildRunSubVoid (hooks : Jvm.JvmHooks IldExt IldHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × IldVal))
    (st : IldState) (rest : List IldVal) : Option (Option IldState ⊕ Option IldVal) :=
  let subSt := initIldState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def ildRunSubRet (hooks : Jvm.JvmHooks IldExt IldHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × IldVal))
    (st : IldState) (rest : List IldVal) : Option (Option IldState ⊕ Option IldVal) :=
  let subSt := initIldState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Level-0 (leaf) hooks for `:ui-cells` image-loading DI & fetcher bytecode. -/
def ildBaseHooks : Jvm.JvmHooks IldExt IldHeap := ildMkHooks

/-- Level-1 compositional hooks dispatching leaf lifted methods (`<init>`, `asCoilBitmapImage`,
    and `CellsImageLoadingBindings$Companion.provides*`) to their lifted JVM bytecode. -/
def ildL1Hooks : Jvm.JvmHooks IldExt IldHeap :=
  ildMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/cells/CellsCoilModel;)V", model :: recv :: rest =>
          ildRunSubVoid ildBaseHooks 15 CellsFetcher_init_prog [(0, recv), (1, model)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10 CellsFetcher_Factory_init_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10 CellsFetcher_Factory_MetroFactory_init_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10 CellsFetcher_Factory_MetroFactory_Companion_init_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10 CellsImageLoadingBindings_Companion_init_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", prov :: recv :: rest =>
          ildRunSubVoid ildBaseHooks 15
            CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_init_prog
            [(0, recv), (1, prov)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10
            CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_Companion_init_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", prov :: recv :: rest =>
          ildRunSubVoid ildBaseHooks 15
            CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_init_prog
            [(0, recv), (1, prov)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10
            CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_Companion_init_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/ImageBitmapExtensions_nonAndroidKt" =>
        match method, desc, st.stack with
        | "asCoilBitmapImage", "(Landroidx/compose/ui/graphics/ImageBitmap;)Lcoil3/BitmapImage;", img :: rest =>
          ildRunSubRet ildBaseHooks 15 ImageBitmapExtensions_nonAndroidKt_asCoilBitmapImage_prog [(0, img)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion" =>
        match method, desc, st.stack with
        | "providesCellsFetcherFactoryIntoFetcherFactories$ComposeLife_ui_cells",
            "(Lcom/alexvanyo/composelife/ui/cells/CellsFetcher$Factory;)Lcom/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType;",
            arg :: recv :: rest =>
          ildRunSubRet ildBaseHooks 25
            CellsImageLoadingBindings_Companion_providesCellsFetcherFactoryIntoFetcherFactories_ComposeLife_ui_cells_prog
            [(0, recv), (1, arg)] st rest
        | "providesCellsKeyerIntoKeyers$ComposeLife_ui_cells",
            "(Lcom/alexvanyo/composelife/ui/cells/CellsKeyer;)Lcom/alexvanyo/composelife/imageloader/di/KeyerWithType;",
            arg :: recv :: rest =>
          ildRunSubRet ildBaseHooks 25
            CellsImageLoadingBindings_Companion_providesCellsKeyerIntoKeyers_ComposeLife_ui_cells_prog
            [(0, recv), (1, arg)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-2 compositional hooks dispatching synthetic constructors, `CellsFetcher$Factory.create`,
    and MetroFactory `Companion` methods to their lifted JVM bytecode. -/
def ildL2Hooks : Jvm.JvmHooks IldExt IldHeap :=
  ildMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          ildRunSubVoid ildBaseHooks 10 CellsFetcher_Factory_init_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: recv :: rest =>
          ildRunSubVoid ildL1Hooks 15 CellsFetcher_Factory_MetroFactory_init_1_prog [(0, recv), (1, marker)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: recv :: rest =>
          ildRunSubVoid ildL1Hooks 15
            CellsFetcher_Factory_MetroFactory_Companion_init_1_prog [(0, recv), (1, marker)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: prov :: recv :: rest =>
          ildRunSubVoid ildL1Hooks 15
            CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_init_1_prog
            [(0, recv), (1, prov), (2, marker)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: prov :: recv :: rest =>
          ildRunSubVoid ildL1Hooks 15
            CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_init_1_prog
            [(0, recv), (1, prov), (2, marker)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory" =>
        match method, desc, st.stack with
        | "create",
            "(Lcom/alexvanyo/composelife/ui/cells/CellsCoilModel;Lcoil3/request/Options;Lcoil3/ImageLoader;)Lcoil3/fetch/Fetcher;",
            loader :: opts :: data :: recv :: rest =>
          ildRunSubRet ildL1Hooks 25 CellsFetcher_Factory_create_prog
            [(0, recv), (1, data), (2, opts), (3, loader)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", "()Lcom/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory;", recv :: rest =>
          ildRunSubRet ildL2Hooks_createHelper 20
            CellsFetcher_Factory_MetroFactory_Companion_create_prog [(0, recv)] st rest
        | "newInstance", "()Lcom/alexvanyo/composelife/ui/cells/CellsFetcher$Factory;", recv :: rest =>
          ildRunSubRet ildL1Hooks 15
            CellsFetcher_Factory_MetroFactory_Companion_newInstance_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory;",
            prov :: recv :: rest =>
          ildRunSubRet ildL2Hooks_createHelper 25
            CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_Companion_create_prog
            [(0, recv), (1, prov)] st rest
        | "providesCellsFetcherFactoryIntoFetcherFactories",
            "(Lcom/alexvanyo/composelife/ui/cells/CellsFetcher$Factory;)Lcom/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType;",
            arg :: recv :: rest =>
          ildRunSubRet ildL1Hooks 25
            CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_Companion_providesCellsFetcherFactoryIntoFetcherFactories_prog
            [(0, recv), (1, arg)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory;",
            prov :: recv :: rest =>
          ildRunSubRet ildL2Hooks_createHelper 25
            CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_Companion_create_prog
            [(0, recv), (1, prov)] st rest
        | "providesCellsKeyerIntoKeyers",
            "(Lcom/alexvanyo/composelife/ui/cells/CellsKeyer;)Lcom/alexvanyo/composelife/imageloader/di/KeyerWithType;",
            arg :: recv :: rest =>
          ildRunSubRet ildL1Hooks 25
            CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_Companion_providesCellsKeyerIntoKeyers_prog
            [(0, recv), (1, arg)] st rest
        | _, _, _ => none
      | _ => none)
where
  ildL2Hooks_createHelper : Jvm.JvmHooks IldExt IldHeap :=
    ildMkHooks
      (runInvokeSpecial := fun st cls method desc =>
        match cls with
        | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory" =>
          match method, desc, st.stack with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: recv :: rest =>
            ildRunSubVoid ildL1Hooks 15 CellsFetcher_Factory_MetroFactory_init_1_prog [(0, recv), (1, marker)] st rest
          | _, _, _ => none
        | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory" =>
          match method, desc, st.stack with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
              marker :: prov :: recv :: rest =>
            ildRunSubVoid ildL1Hooks 15
              CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_init_1_prog
              [(0, recv), (1, prov), (2, marker)] st rest
          | _, _, _ => none
        | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory" =>
          match method, desc, st.stack with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
              marker :: prov :: recv :: rest =>
            ildRunSubVoid ildL1Hooks 15
              CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_init_1_prog
              [(0, recv), (1, prov), (2, marker)] st rest
          | _, _, _ => none
        | _ => none)

/-- Level-3 compositional hooks dispatching `MetroFactory.invoke()` bridges to lifted `invoke`. -/
def ildL3Hooks : Jvm.JvmHooks IldExt IldHeap :=
  ildMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/cells/CellsFetcher$Factory;", recv :: rest =>
          ildRunSubRet ildL2Hooks 20 CellsFetcher_Factory_MetroFactory_invoke_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType;", recv :: rest =>
          ildRunSubRet ildL2Hooks 25
            CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_invoke_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/imageloader/di/KeyerWithType;", recv :: rest =>
          ildRunSubRet ildL2Hooks 25
            CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_invoke_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)

/-! ### 1. `ImageBitmapExtensions_nonAndroidKt` (1 program) -/

theorem imageBitmapExtensions_asCoilBitmapImage_equiv (w h : UInt32) (hp : IldHeap) :
    ∃ endSt,
      Jvm.runJvmRes ildBaseHooks 15 ImageBitmapExtensions_nonAndroidKt_asCoilBitmapImage_prog
        (initIldState [(0, .ext (.imageBitmap w h))] hp {}) =
        some (.ext (.coilBitmapImage w h), endSt) := by
  jvm_prove

/-! ### 2. `CellsFetcher` (3 programs) -/

theorem cellsFetcher_init_and_clinit_equiv (hp : IldHeap) :
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[.instance ildClsCellsFetcher [], .instance ildClsCellsCoilModel []] }
    (∃ endSt,
      Jvm.runJvmRes ildBaseHooks 15 CellsFetcher_init_prog
        (initIldState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellsCoilModel" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ildBaseHooks 10 CellsFetcher_clinit_prog
        (initIldState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ildClsCellsFetcher "$stable" = some (.i32 8)) := by
  dsimp only
  constructor
  · jvm_prove
  · jvm_prove

theorem cellsFetcher_fetch_equiv (m : IldModelSpec) (hp : IldHeap) :
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[
          .instance ildClsCellsFetcher [("cellsCoilModel", .heapRef 1)],
          .instance ildClsCellsCoilModel (ildModelFields m)] }
    let expectedW := hp.roundToIntFn (m.scaledPixelSize * Jvm.i32ToFloat32 m.cwWidth)
    let expectedH := hp.roundToIntFn (m.scaledPixelSize * Jvm.i32ToFloat32 m.cwHeight)
    ∃ endSt,
      Jvm.runJvmRes ildL1Hooks 220 CellsFetcher_fetch_prog
        (initIldState [(0, .heapRef 0), (1, .ext (.anyRef 99))] hp jh0) =
        some (.heapRef 4, endSt) ∧
      -- Returns ImageFetchResult(coilBitmapImage(expectedW, expectedH), isSampled=false, MEMORY)
      endSt.jvmHeap.readField? (.heapRef 4) "image" = some (.ext (.coilBitmapImage expectedW expectedH)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "isSampled" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "dataSource" = some (.ext .dataSourceMemory) ∧
      -- Balanced Canvas.save() / Canvas.restore()
      endSt.heap.canvasSaves = hp.canvasSaves + 1 ∧
      endSt.heap.canvasRestores = hp.canvasRestores + 1 ∧
      -- DrawParams restored to original values after drawCells
      endSt.jvmHeap.readField? (.heapRef 3) "density" = some (.ext (.density 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "layoutDirection" = some (.ext (.layoutDir 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "canvas" = some (.ext (.canvas 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "size" = some (.i64 0) ∧
      -- Exact drawCells invocation recorded
      endSt.heap.drawRecords =
        { cellStateId := m.cellStateId, aliveColor := m.aliveColor, deadColor := m.deadColor,
          cwWidth := m.cwWidth, cwHeight := m.cwHeight,
          scaledPixelSize := m.scaledPixelSize, shapeId := m.shapeId } :: hp.drawRecords := by
  jvm_prove

/-! ### 3. `CellsFetcher$Factory` (4 programs) -/

theorem cellsFetcher_factory_equiv (optsId loaderId : Nat) (hp : IldHeap) :
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[.instance ildClsCellsFetcherFactory [], .instance ildClsCellsCoilModel []] }
    (∃ s, Jvm.runJvmRes ildBaseHooks 10 CellsFetcher_Factory_init_prog
      (initIldState [(0, .heapRef 0)] hp jh0) = some (.unit, s)) ∧
    (∃ endSt, Jvm.runJvmRes ildL1Hooks 25 CellsFetcher_Factory_create_prog
      (initIldState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.coilOptions optsId)),
        (3, .ext (.imageLoader loaderId))] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellsCoilModel" = some (.heapRef 1)) ∧
    (∃ endSt, Jvm.runJvmRes ildL2Hooks 30 CellsFetcher_Factory_create_1_prog
      (initIldState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.coilOptions optsId)),
        (3, .ext (.imageLoader loaderId))] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellsCoilModel" = some (.heapRef 1)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 5 CellsFetcher_Factory_clinit_prog
      (initIldState [] hp {}) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 4. `CellsFetcher$Factory$MetroFactory` & `$Companion` (11 programs) -/

theorem cellsFetcher_factory_metroFactory_equiv (hp : IldHeap) :
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[.instance ildClsCellsFetcherFactoryMF [],
                     .instance ildClsCellsFetcherFactoryMFComp []] }
    let jhS := jh0.setStatic ildClsCellsFetcherFactoryMF "Companion" (.heapRef 1)
    (∃ s, Jvm.runJvmRes ildBaseHooks 10 CellsFetcher_Factory_MetroFactory_init_prog
      (initIldState [(0, .heapRef 0)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 15 CellsFetcher_Factory_MetroFactory_init_1_prog
      (initIldState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 20 CellsFetcher_Factory_MetroFactory_clinit_prog
      (initIldState [] hp {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? ildClsCellsFetcherFactoryMF "Companion" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 10 CellsFetcher_Factory_MetroFactory_Companion_init_prog
      (initIldState [(0, .heapRef 1)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 15 CellsFetcher_Factory_MetroFactory_Companion_init_1_prog
      (initIldState [(0, .heapRef 1), (1, .null)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 20 CellsFetcher_Factory_MetroFactory_Companion_create_prog
      (initIldState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 20 CellsFetcher_Factory_MetroFactory_Companion_newInstance_prog
      (initIldState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 20 CellsFetcher_Factory_MetroFactory_create_prog
      (initIldState [] hp jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 20 CellsFetcher_Factory_MetroFactory_newInstance_prog
      (initIldState [] hp jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 20 CellsFetcher_Factory_MetroFactory_invoke_prog
      (initIldState [(0, .heapRef 0)] hp jhS) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ildL3Hooks 25 CellsFetcher_Factory_MetroFactory_invoke_1_prog
      (initIldState [(0, .heapRef 0)] hp jhS) = some (.heapRef 2, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 5. `CellsImageLoadingBindings` & `$Companion` (5 programs) -/

theorem cellsImageLoadingBindings_equiv (hp : IldHeap) :
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[.instance ildClsBindingsComp [],
                     .instance ildClsCellsFetcherFactory [],
                     .instance ildClsCellsKeyer []] }
    let jhS := jh0.setStatic ildClsBindingsComp "$$INSTANCE" (.heapRef 0)
    (∃ s, Jvm.runJvmRes ildBaseHooks 10 CellsImageLoadingBindings_Companion_init_prog
      (initIldState [(0, .heapRef 0)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 15 CellsImageLoadingBindings_Companion_clinit_prog
      (initIldState [] hp {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? ildClsBindingsComp "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 10 CellsImageLoadingBindings_clinit_prog
      (initIldState [] hp jhS) = some (.unit, s) ∧
      s.jvmHeap.getStatic? ildClsBindings "Companion" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 25
      CellsImageLoadingBindings_Companion_providesCellsFetcherFactoryIntoFetcherFactories_ComposeLife_ui_cells_prog
      (initIldState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 3) "fetcherFactory" = some (.heapRef 1)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 25
      CellsImageLoadingBindings_Companion_providesCellsKeyerIntoKeyers_ComposeLife_ui_cells_prog
      (initIldState [(0, .heapRef 0), (1, .heapRef 2)] hp jh0) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 3) "keyer" = some (.heapRef 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 6. `ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory` & `$Companion` (10 programs) -/

theorem providesCellsFetcherFactoryMetroFactory_equiv (hp : IldHeap) :
    let prov : IldVal := .ext (.provider (.heapObj 3))
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[.instance ildClsProvFetcherMF [("cellsFetcherFactory", prov)],
                     .instance ildClsProvFetcherMFComp [],
                     .instance ildClsBindingsComp [],
                     .instance ildClsCellsFetcherFactory []] }
    let jhS := (jh0.setStatic ildClsProvFetcherMF "Companion" (.heapRef 1)).setStatic
      ildClsBindingsComp "$$INSTANCE" (.heapRef 2)
    (∃ s, Jvm.runJvmRes ildBaseHooks 15
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_init_prog
      (initIldState [(0, .heapRef 0), (1, prov)] hp jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "cellsFetcherFactory" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 15
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_init_1_prog
      (initIldState [(0, .heapRef 0), (1, prov), (2, .null)] hp jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "cellsFetcherFactory" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 20
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_clinit_prog
      (initIldState [] hp {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? ildClsProvFetcherMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? ildClsProvFetcherMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 10
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_Companion_init_prog
      (initIldState [(0, .heapRef 1)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_Companion_create_prog
      (initIldState [(0, .heapRef 1), (1, prov)] hp jh0) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "cellsFetcherFactory" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_Companion_providesCellsFetcherFactoryIntoFetcherFactories_prog
      (initIldState [(0, .heapRef 1), (1, .heapRef 3)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "fetcherFactory" = some (.heapRef 3)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_create_prog
      (initIldState [(0, prov)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "cellsFetcherFactory" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_providesCellsFetcherFactoryIntoFetcherFactories_prog
      (initIldState [(0, .heapRef 3)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "fetcherFactory" = some (.heapRef 3)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_invoke_prog
      (initIldState [(0, .heapRef 0)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "fetcherFactory" = some (.heapRef 3)) ∧
    (∃ s, Jvm.runJvmRes ildL3Hooks 30
      CellsImageLoadingBindings_Companion_ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory_invoke_1_prog
      (initIldState [(0, .heapRef 0)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "fetcherFactory" = some (.heapRef 3)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 7. `ProvidesCellsKeyerIntoKeyersMetroFactory` & `$Companion` (10 programs) -/

theorem providesCellsKeyerMetroFactory_equiv (hp : IldHeap) :
    let prov : IldVal := .ext (.provider (.heapObj 3))
    let jh0 : Jvm.JvmHeap IldExt :=
      { objects := #[.instance ildClsProvKeyerMF [("cellsKeyer", prov)],
                     .instance ildClsProvKeyerMFComp [],
                     .instance ildClsBindingsComp [],
                     .instance ildClsCellsKeyer []] }
    let jhS := (jh0.setStatic ildClsProvKeyerMF "Companion" (.heapRef 1)).setStatic
      ildClsBindingsComp "$$INSTANCE" (.heapRef 2)
    (∃ s, Jvm.runJvmRes ildBaseHooks 15
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_init_prog
      (initIldState [(0, .heapRef 0), (1, prov)] hp jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "cellsKeyer" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 15
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_init_1_prog
      (initIldState [(0, .heapRef 0), (1, prov), (2, .null)] hp jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "cellsKeyer" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 20
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_clinit_prog
      (initIldState [] hp {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? ildClsProvKeyerMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? ildClsProvKeyerMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes ildBaseHooks 10
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_Companion_init_prog
      (initIldState [(0, .heapRef 1)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_Companion_create_prog
      (initIldState [(0, .heapRef 1), (1, prov)] hp jh0) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "cellsKeyer" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL1Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_Companion_providesCellsKeyerIntoKeyers_prog
      (initIldState [(0, .heapRef 1), (1, .heapRef 3)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "keyer" = some (.heapRef 3)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_create_prog
      (initIldState [(0, prov)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "cellsKeyer" = some prov) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_providesCellsKeyerIntoKeyers_prog
      (initIldState [(0, .heapRef 3)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "keyer" = some (.heapRef 3)) ∧
    (∃ s, Jvm.runJvmRes ildL2Hooks 25
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_invoke_prog
      (initIldState [(0, .heapRef 0)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "keyer" = some (.heapRef 3)) ∧
    (∃ s, Jvm.runJvmRes ildL3Hooks 30
      CellsImageLoadingBindings_Companion_ProvidesCellsKeyerIntoKeyersMetroFactory_invoke_1_prog
      (initIldState [(0, .heapRef 0)] hp jhS) = some (.heapRef 4, s) ∧
      s.jvmHeap.readField? (.heapRef 4) "type" = some (.ext (.kClass ildClsCellsCoilModel)) ∧
      s.jvmHeap.readField? (.heapRef 4) "keyer" = some (.heapRef 3)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 8. Metro `AppScope` Contribution Hint (1 program) -/

theorem metroHint_cellsImageLoadingBindings_throws_neverCalled (tag : Nat) (hp : IldHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers ildBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUiCellsDiCellsImageLoadingBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initIldState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initIldState, Jvm.initJvmState]; jvm_auto_step
  · rfl

end UiCells.KotlinJvmVerification
