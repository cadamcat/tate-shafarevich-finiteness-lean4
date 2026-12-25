-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Flag

/-!
# Cutwise operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

variable {κ₁ : HX.Sig G} {D : HX G κ₁} {κ₂ : HX.Sig G} {E : HX G κ₂} {V : C.Obj} {W : D.Obj} {U : E.Obj} {s : Grain G} {a b : ℝˢ}

/-- Monotone, endpoint-preserving legal map between subobject lattices. -/
structure CutMap (V : C.Obj) (W : D.Obj) where
  toFun : V.Sub → W.Sub
  mono : Monotone toFun
  bot : toFun ⊥ = ⊥
  top : toFun ⊤ = ⊤
  legal : Legal toFun

namespace Obj.Flag

structure ZipOK (f : V.Sub → W.Sub → U.Sub) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  bot : f ⊥ ⊥ = ⊥
  top : f ⊤ ⊤ = ⊤

section
variable {X : V.Flag} {Y : W.Flag} {f : V.Sub → W.Sub → U.Sub}

theorem ZipOK.grained (h : ZipOK f) (hx : X.On s) (hy : Y.On s) :
    Grained (fun t => f (X.cut t) (Y.cut t)) s where
  le k := h.mono (hx.le k) (hy.le k)
  full k := by rw [hx.full k,hy.full k,h.top]
  empty k := by rw [hx.empty k,hy.empty k,h.bot]

def zip (X : V.Flag) (Y : W.Flag) (f : V.Sub → W.Sub → U.Sub)
    (h : ZipOK f) (l : Legal f) : U.Flag :=
  ⟨_, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) (Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto V J)) (legal_auto X J)) a)) (Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto W J)) (legal_auto Y J)) a),
    let ⟨_,x⟩ := X.grain
    let ⟨_,y⟩ := Y.grain
    ⟨_,h.grained (x.mono Grain.subset_union_left) (y.mono Grain.subset_union_right)⟩⟩

variable {h : ZipOK f} {l : Legal f}

@[simp] theorem cut_zip (t) : (X.zip Y f h l).cut t = f (X.cut t) (Y.cut t) := rfl

theorem On.zip (hx : X.On s) (hy : Y.On s) : (X.zip Y f h l).On s :=
  h.grained hx hy

theorem Within.zip (hx : X.Within a b) (hy : Y.Within a b) :
    (X.zip Y f h l).Within a b where
  low k := by rw [cut_zip,hx.low k,hy.low k,h.top]
  high k := by rw [cut_zip,hx.high k,hy.high k,h.bot]

end

theorem legal_zip : Legal (@zip G κ C κ₁ D κ₂ E) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj D), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → HX.Obj E), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Flag
    (x i)), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → Flag (x_1 i)), Plot x_4 → ∀ (x_5 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i) → Obj.Sub (x_1 i) → Obj.Sub (x_2 i)), Plot x_5 → ∀ (x_6 : ∀ (i : NSA.Obj.El ↑I), ZipOK
    (x_5 i)), Plot x_6 → ∀ (x_7 : ∀ (i : NSA.Obj.El ↑I), Legal (x_5 i)), Plot x_7 → Plot fun i => zip (x_3 i) (x_4 i) (x_5 i) (x_6 i) (x_7 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun
    fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 => h J_7 (fun j => x (ieval r (ieval r_1 (ieval r_2
    (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5) r_6) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3
    (ieval r_4 (ieval r_5 (ieval r_6 j))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5) r_6) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))))
    (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5) r_6) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex a_3 r_3) r_4) r_5) r_6) (fun j => x_4 (ieval r_4 (ieval r_5 (ieval r_6 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_4 r_4) r_5) r_6) (fun j => x_5 (ieval r_5 (ieval r_6 j))) (Plot.reindex (Plot.reindex a_5 r_5) r_6)
    (fun j => x_6 (ieval r_6 j)) (Plot.reindex a_6 r_6) x_7 a_7
  refine fun I V' hV W' hW U' hU X hx Y hy f hf h hh l hl => (?_ : Plot fun i => zip (X i) (Y i) (f i) (h i) (l i))
  obtain ⟨r,_,x⟩ := grains hx.asLegal
  obtain ⟨t,_,y⟩ := grains hy.asLegal
  refine plot_of (ls := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Grain.legal_union J) (Plot.app (‹Legal r› J) a)) (Plot.app (‹Legal t› J) a)) (fun i => r i ∪ t i) (fun i =>
    ((x i).mono Grain.subset_union_left).zip ((y i).mono Grain.subset_union_right)) ?_
  change Plot (fun i z => f i ((X i).cut z) ((Y i).cut z))
  exact plot_fun fun J r x a =>
          Plot.app
            (Plot.app (Plot.app (Plot.asLegal hf J) (Plot.app (legal_ieval_const r J) (plot_id J)))
              (Plot.app
                (Plot.app
                  (Plot.app (legal_cut J)
                    (Plot.app (Plot.asLegal hV J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                  (Plot.app (Plot.asLegal hx J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                a))
            (Plot.app
              (Plot.app
                (Plot.app (legal_cut J)
                  (Plot.app (Plot.asLegal hW J) (Plot.app (legal_ieval_const r J) (plot_id J))))
                (Plot.app (Plot.asLegal hy J) (Plot.app (legal_ieval_const r J) (plot_id J))))
              a)

instance : Min V.Flag := ⟨fun X Y => X.zip (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                      (legal_ieval_const r J_1) (plot_id J_1)))) a_1) Y (· ⊓ ·)
  ⟨fun x y => inf_le_inf x y, inf_idem _, inf_idem _⟩⟩

instance : Max V.Flag := ⟨fun X Y => X.zip (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_sup J_1) (legal_auto V J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                      (legal_ieval_const r J_1) (plot_id J_1)))) a_1) Y (· ⊔ ·)
  ⟨fun x y => sup_le_sup x y, sup_idem _, sup_idem _⟩⟩

instance : Lattice V.Flag where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ x y t := le_inf (x t) (y t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ x y t := sup_le (x t) (y t)

variable {X Y : V.Flag}

@[simp] theorem cut_inf (X Y : V.Flag) (t) : (X ⊓ Y).cut t = X.cut t ⊓ Y.cut t := rfl

set_option maxRecDepth 100000 in
theorem legal_inf : Legal (fun (V : C.Obj) (X Y : V.Flag) => X ⊓ Y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q6 := C.zoneSpace
                                                                                    let q11 := space C
                                                                                    exact fun (q1 : Probe) => have q78 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                      have q76 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Flag (q4 (ieval q8 j))) (q10 : Plot q9) =>
                                                                                      have q74 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : (j : NSA.Obj.El q12.obj) → Flag (q4 (ieval q8 (ieval q13 j))))
                                                                                      (q15 : Plot q14) => have q16 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q12) (plot_id q12) :); have q17 := (Plot.app
                                                                                      (@legal_ieval_const q7.obj q2.obj q8 q12) q16 :); have q18 := (Plot.app (@legal_zip G κ C κ C κ C q12) (Plot.app (Plot.asLegal q5 q12) q17) :);
                                                                                      have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q5 q12) q17) :); have q20 := (Plot.app q19 (Plot.app (Plot.asLegal q5 q12) q17) :);
                                                                                      have q21 := (Plot.app q20 (Plot.app (Plot.asLegal q10 q12) q16) :); have q38 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q12.obj))
                                                                                      (q24 : (j : NSA.Obj.El q22.obj) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q23 j))))) (q25 : Plot q24) => have q36 := (fun (q26 : Probe) (q27 : NSA.Obj.El
                                                                                      (Arr q26.obj q22.obj)) (q28 : (j : NSA.Obj.El q26.obj) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q23 (ieval q27 j)))))) (q29 : Plot q28) =>
                                                                                      have q30 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q26) (plot_id q26) :); have q31 := (Plot.app
                                                                                      (@legal_ieval_const q22.obj q12.obj q23 q26) q30 :); have q32 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q26) q31 :); have q33 := (Plot.app
                                                                                      (@legal_ieval_const q7.obj q2.obj q8 q26) q32 :); have q34 := (Plot.app (@Sub.legal_inf G κ C q26) (Plot.app (Plot.asLegal q5 q26) q33) :);
                                                                                      have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q25 q26) q30) :); (Plot.app q35 q29 :) :); (@plot_fun q22 (fun i => Obj.Sub (q4 (ieval q8 (ieval q13
                                                                                      (ieval q23 i))))) (fun i x => Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q23 i))))) q6 q6 (fun i => Sub.instLawZoneSpace) (fun i x => Sub.instLawZoneSpace)
                                                                                      (fun i x2 => q24 i ⊓ x2) q36 :) :); have q39 := (@plot_fun q12 (fun i => Obj.Sub (q4 (ieval q8 (ieval q13 i)))) (fun i x => Obj.Sub (q4 (ieval q8
                                                                                      (ieval q13 i))) → Obj.Sub (q4 (ieval q8 (ieval q13 i)))) q6 (Space.hom q6 q6) (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom)
                                                                                      (fun i x1 x2 => x1 ⊓ x2) q38 :); have q51 : (∀ (q40 : NSA.Obj.El q12.obj), ZipOK (G := G) (κ := κ) (C := C) (V := q4 (ieval q8
                                                                                                                         (ieval q13 q40))) min) := (fun (q40 : NSA.Obj.El q12.obj) => let q42 := (q4 (ieval q8 (ieval q13 q40)) :);
                                                                                      have q48 := (fun {q41 : Obj.Sub q42} {q43 : Obj.Sub q42} {q44 : Obj.Sub q42} {q45 : Obj.Sub q42} (q46 : q41 ≤ q44) (q47 : q43 ≤ q45) =>
                                                                                      inf_le_inf q46 q47 :); have q49 := (@inf_idem (Obj.Sub q42) Sub.instLattice.toSemilatticeInf ⊥ :); have q50 := (@inf_idem
                                                                                      (Obj.Sub q42) Sub.instLattice.toSemilatticeInf ⊤ :); (ZipOK.mk @q48 q49 q50 :) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                      (Plot.app q21 q15) q39) q51 (plot_proof q51) :); have q72 : (∀ (q53 : NSA.Obj.El q12.obj) (q54 : Probe), Plot fun (i : NSA.Obj.El q54.obj)
                                                                                                                                         (x1 x2 : Obj.Sub (q4 (ieval q8 (ieval q13 q53)))) => x1 ⊓ x2) := (fun (q53 : NSA.Obj.El q12.obj) =>
                                                                                      let q58 := (q4 (ieval q8 (ieval q13 q53)) :); (fun (q54 : Probe) => have q69 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q54.obj))
                                                                                      (q57 : NSA.Obj.El q55.obj → Obj.Sub q58) (q59 : Plot q57) => have q67 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q55.obj))
                                                                                      (q62 : NSA.Obj.El q60.obj → Obj.Sub q58) (q63 : Plot q62) => have q64 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q58 q60 :); have q65 := (Plot.app
                                                                                      (@legal_ieval_const q60.obj q55.obj q61 q60) (plot_id q60) :); have q66 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q60) q64) (Plot.app
                                                                                      (Plot.asLegal q59 q60) q65) :); (Plot.app q66 q63 :) :); (@plot_fun q55 (fun i => Obj.Sub q58) (fun i x => Obj.Sub q58) q6 q6 (fun i =>
                                                                                      Sub.instLawZoneSpace) (fun i x => Sub.instLawZoneSpace) (fun i x2 => q57 i ⊓ x2) q67 :) :); (@plot_fun q54 (fun i => Obj.Sub q58) (fun i x =>
                                                                                      Obj.Sub q58 → Obj.Sub q58) q6 (Space.hom q6 q6) (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x1 x2 => x1 ⊓ x2) q69 :) :) :);
                                                                                      (@Plot.app _ _ _ _ _ _ _ _ q52 q72 (@plot_proof q12 _ q72) :) :); (@plot_fun q7 (fun i => Flag (q4 (ieval q8 i))) (fun i x => Flag (q4
                                                                                      (ieval q8 i))) q11 q11 (fun i => instLawSpace) (fun i x => instLawSpace) (fun i Y => q9 i ⊓ Y) q74 :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x =>
                                                                                      Flag (q4 i) → Flag (q4 i)) q11 (Space.hom q11 q11) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X Y => X ⊓ Y) q76 :) :);
                                                                                      (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → Flag x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6))
                                                                                         (Space.hom q11 (Space.hom q11 q11)) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i V X Y => X ⊓ Y) q78 :))

theorem On.inf (hx : X.On s) (hy : Y.On s) : (X ⊓ Y).On s := hx.zip hy

theorem Within.inf (hx : X.Within a b) (hy : Y.Within a b) :
    (X ⊓ Y).Within a b := hx.zip hy


@[simp] theorem cut_sup (X Y : V.Flag) (t) : (X ⊔ Y).cut t = X.cut t ⊔ Y.cut t := rfl

set_option maxRecDepth 100000 in
theorem legal_sup : Legal (fun (V : C.Obj) (X Y : V.Flag) => X ⊔ Y) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q6 := C.zoneSpace
                                                                                    let q11 := space C
                                                                                    exact fun (q1 : Probe) => have q78 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                      have q76 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Flag (q4 (ieval q8 j))) (q10 : Plot q9) =>
                                                                                      have q74 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : (j : NSA.Obj.El q12.obj) → Flag (q4 (ieval q8 (ieval q13 j))))
                                                                                      (q15 : Plot q14) => have q16 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q12) (plot_id q12) :); have q17 := (Plot.app
                                                                                      (@legal_ieval_const q7.obj q2.obj q8 q12) q16 :); have q18 := (Plot.app (@legal_zip G κ C κ C κ C q12) (Plot.app (Plot.asLegal q5 q12) q17) :);
                                                                                      have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q5 q12) q17) :); have q20 := (Plot.app q19 (Plot.app (Plot.asLegal q5 q12) q17) :);
                                                                                      have q21 := (Plot.app q20 (Plot.app (Plot.asLegal q10 q12) q16) :); have q38 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q12.obj))
                                                                                      (q24 : (j : NSA.Obj.El q22.obj) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q23 j))))) (q25 : Plot q24) => have q36 := (fun (q26 : Probe) (q27 : NSA.Obj.El
                                                                                      (Arr q26.obj q22.obj)) (q28 : (j : NSA.Obj.El q26.obj) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q23 (ieval q27 j)))))) (q29 : Plot q28) =>
                                                                                      have q30 := (Plot.app (@legal_ieval_const q26.obj q22.obj q27 q26) (plot_id q26) :); have q31 := (Plot.app
                                                                                      (@legal_ieval_const q22.obj q12.obj q23 q26) q30 :); have q32 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q26) q31 :); have q33 := (Plot.app
                                                                                      (@legal_ieval_const q7.obj q2.obj q8 q26) q32 :); have q34 := (Plot.app (@Sub.legal_sup G κ C q26) (Plot.app (Plot.asLegal q5 q26) q33) :);
                                                                                      have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q25 q26) q30) :); (Plot.app q35 q29 :) :); (@plot_fun q22 (fun i => Obj.Sub (q4 (ieval q8 (ieval q13
                                                                                      (ieval q23 i))))) (fun i x => Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q23 i))))) q6 q6 (fun i => Sub.instLawZoneSpace) (fun i x => Sub.instLawZoneSpace)
                                                                                      (fun i x2 => q24 i ⊔ x2) q36 :) :); have q39 := (@plot_fun q12 (fun i => Obj.Sub (q4 (ieval q8 (ieval q13 i)))) (fun i x => Obj.Sub (q4 (ieval q8
                                                                                      (ieval q13 i))) → Obj.Sub (q4 (ieval q8 (ieval q13 i)))) q6 (Space.hom q6 q6) (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom)
                                                                                      (fun i x1 x2 => x1 ⊔ x2) q38 :); have q51 : (∀ (q40 : NSA.Obj.El q12.obj), ZipOK (G := G) (κ := κ) (C := C) (V := q4 (ieval q8
                                                                                                                         (ieval q13 q40))) max) := (fun (q40 : NSA.Obj.El q12.obj) => let q42 := (q4 (ieval q8 (ieval q13 q40)) :);
                                                                                      have q48 := (fun {q41 : Obj.Sub q42} {q43 : Obj.Sub q42} {q44 : Obj.Sub q42} {q45 : Obj.Sub q42} (q46 : q41 ≤ q44) (q47 : q43 ≤ q45) =>
                                                                                      sup_le_sup q46 q47 :); have q49 := (@sup_idem (Obj.Sub q42) Sub.instLattice.toSemilatticeSup ⊥ :); have q50 := (@sup_idem
                                                                                      (Obj.Sub q42) Sub.instLattice.toSemilatticeSup ⊤ :); (ZipOK.mk @q48 q49 q50 :) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                      (Plot.app q21 q15) q39) q51 (plot_proof q51) :); have q72 : (∀ (q53 : NSA.Obj.El q12.obj) (q54 : Probe), Plot fun (i : NSA.Obj.El q54.obj)
                                                                                                                                         (x1 x2 : Obj.Sub (q4 (ieval q8 (ieval q13 q53)))) => x1 ⊔ x2) := (fun (q53 : NSA.Obj.El q12.obj) =>
                                                                                      let q58 := (q4 (ieval q8 (ieval q13 q53)) :); (fun (q54 : Probe) => have q69 := (fun (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q54.obj))
                                                                                      (q57 : NSA.Obj.El q55.obj → Obj.Sub q58) (q59 : Plot q57) => have q67 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q55.obj))
                                                                                      (q62 : NSA.Obj.El q60.obj → Obj.Sub q58) (q63 : Plot q62) => have q64 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q58 q60 :); have q65 := (Plot.app
                                                                                      (@legal_ieval_const q60.obj q55.obj q61 q60) (plot_id q60) :); have q66 := (Plot.app (Plot.app (@Sub.legal_sup G κ C q60) q64) (Plot.app
                                                                                      (Plot.asLegal q59 q60) q65) :); (Plot.app q66 q63 :) :); (@plot_fun q55 (fun i => Obj.Sub q58) (fun i x => Obj.Sub q58) q6 q6 (fun i =>
                                                                                      Sub.instLawZoneSpace) (fun i x => Sub.instLawZoneSpace) (fun i x2 => q57 i ⊔ x2) q67 :) :); (@plot_fun q54 (fun i => Obj.Sub q58) (fun i x =>
                                                                                      Obj.Sub q58 → Obj.Sub q58) q6 (Space.hom q6 q6) (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x1 x2 => x1 ⊔ x2) q69 :) :) :);
                                                                                      (@Plot.app _ _ _ _ _ _ _ _ q52 q72 (@plot_proof q12 _ q72) :) :); (@plot_fun q7 (fun i => Flag (q4 (ieval q8 i))) (fun i x => Flag (q4
                                                                                      (ieval q8 i))) q11 q11 (fun i => instLawSpace) (fun i x => instLawSpace) (fun i Y => q9 i ⊔ Y) q74 :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x =>
                                                                                      Flag (q4 i) → Flag (q4 i)) q11 (Space.hom q11 q11) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X Y => X ⊔ Y) q76 :) :);
                                                                                      (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → Flag x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6))
                                                                                         (Space.hom q11 (Space.hom q11 q11)) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i V X Y => X ⊔ Y) q78 :))

theorem On.sup (hx : X.On s) (hy : Y.On s) : (X ⊔ Y).On s := hx.zip hy

theorem Within.sup (hx : X.Within a b) (hy : Y.Within a b) :
    (X ⊔ Y).Within a b := hx.zip hy

instance : IsModularLattice V.Flag where
  sup_inf_le_assoc_of_le := by
    intro X Y Z h t
    exact IsModularLattice.sup_inf_le_assoc_of_le _ (h t)

end Obj.Flag

namespace CutMap

instance : CoeFun (CutMap V W) (fun _ => V.Sub → W.Sub) := ⟨toFun⟩

attribute [simp] bot top

instance : Law (CutMap V W) (C.zoneSpace.hom D.zoneSpace) := Law.pull toFun
instance : AllLegal (CutMap V W) := ⟨fun f => f.legal⟩

theorem legal_mk : Legal (@CutMap.mk G κ C κ₁ D) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj D), Plot (α := fun i => HX.Obj D)
    (S := Space.prod (internalSpace Dyn) (Space.prod D.zoneSpace D.zoneSpace)) x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i) → Obj.Sub (x_1 i)), Plot (α := fun i => Obj.Sub (x i) → Obj.Sub (x_1 i))
    (S := Space.hom C.zoneSpace D.zoneSpace) x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Monotone (x_2 i)), Plot (α := fun i => Monotone (x_2 i)) (S := trivialSpace Unit) x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), x_2 i ⊥ = ⊥), Plot (α := fun i =>
    x_2 i ⊥ = ⊥) (S := trivialSpace Unit) x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I), x_2 i ⊤ = ⊤), Plot (α := fun i => x_2 i ⊤ = ⊤) (S := trivialSpace Unit) x_5 → ∀ (x_6 : ∀ (i : NSA.Obj.El ↑I), Legal (x_2 i)), Plot (α := fun i => Legal (x_2 i))
    (S := trivialSpace Unit) x_6 → Plot (α := fun i => CutMap (x i) (x_1 i)) (S := Space.hom C.zoneSpace D.zoneSpace) fun i => { toFun := x_2 i, mono := x_3 i, bot := x_4 i, top := x_5 i, legal := x_6 i } from fun I => plot_fun
    (α := fun i => HX.Obj C) (β := fun i x => {W : HX.Obj D} → (toFun : Obj.Sub x → Obj.Sub W) → Monotone toFun → toFun ⊥ = ⊥ → toFun ⊤ = ⊤ → Legal toFun → CutMap x W) fun J r x a => plot_fun (α := fun i => HX.Obj D) (β := fun i x_1 =>
    (toFun : Obj.Sub (x i) → Obj.Sub x_1) → Monotone toFun → toFun ⊥ = ⊥ → toFun ⊤ = ⊤ → Legal toFun → CutMap (x i) x_1) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.Sub (x (ieval r i)) → Obj.Sub (x_1 i)) (β := fun i x_2 =>
    Monotone x_2 → x_2 ⊥ = ⊥ → x_2 ⊤ = ⊤ → Legal x_2 → CutMap (x (ieval r i)) (x_1 i)) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => Monotone (x_2 i)) (β := fun i x_3 => x_2 i ⊥ = ⊥ → x_2 i ⊤ = ⊤ → Legal (x_2 i) → CutMap (x (ieval r
    (ieval r_1 i))) (x_1 (ieval r_1 i))) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => Eq (α := Obj.Sub (x_1 (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i) ⊥) ⊥) (β := fun i x_4 => Eq (α := Obj.Sub (x_1 (ieval r_1 (ieval r_2 i)))) (x_2
    (ieval r_2 i) ⊤) ⊤ → Legal (α := Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 i)))) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i)) → CutMap (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1 (ieval r_1 (ieval r_2 i))))
    fun J_4 r_3 x_4 a_4 => plot_fun (α := fun i => Eq (α := Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i)) ⊤) ⊤) (β := fun i x_5 => Legal (α := Obj.Sub (x (ieval r (ieval r_1 (ieval r_2
    (ieval r_3 i))))) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i))) → CutMap (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) fun J_5 r_4 x_5 a_5 =>
    plot_fun (α := fun i => Legal (α := Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))))
    (β := fun i x_6 => CutMap (x (ieval r (ieval r_1
    (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) fun J_6 r_5 x_6 a_6 => h J_6 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun j => HX.Obj C) (Plot.reindex (α := fun i => HX.Obj C) a r) r_1) r_2) r_3) r_4) r_5) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))) (Plot.reindex (α := fun j => HX.Obj D) (Plot.reindex (α := fun j => HX.Obj D) (Plot.reindex (α := fun j => HX.Obj D) (Plot.reindex (α := fun j => HX.Obj D) (Plot.reindex (α := fun i => HX.Obj D) a_1 r_1) r_2) r_3) r_4) r_5) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex (α := fun j => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex (α := fun j => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (α := fun j => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 j)))) → Obj.Sub (x_1 (ieval r_1 (ieval r_2 j)))) (Plot.reindex (α := fun i => Obj.Sub (x (ieval r (ieval r_1 i))) → Obj.Sub (x_1 (ieval r_1 i))) a_2 r_2) r_3) r_4) r_5) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (α := fun j => Monotone (α := Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (α := fun j => Monotone (α := Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))) (x_2 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (α := fun i => Monotone (α := Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 i))))) (x_2 (ieval r_2 i))) a_3 r_3) r_4) r_5) (fun j => x_4 (ieval r_4 (ieval r_5 j))) (Plot.reindex (α := fun j => Eq (α := Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j))) ⊥) ⊥) (Plot.reindex (α := fun i => Eq (α := Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i)) ⊥) ⊥) a_4 r_4) r_5) (fun j => x_5 (ieval r_5 j)) (Plot.reindex (α := fun i => Eq (α := Obj.Sub (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) ⊤) ⊤) a_5 r_5) x_6 a_6
  refine fun I V' hV W' hW f hf m hm b' hb t ht l hl => (?_ : Plot (α := fun i => CutMap (V' i) (W' i)) (S := Space.hom C.zoneSpace D.zoneSpace) fun i => { toFun := f i, mono := m i, bot := b' i, top := t i, legal := l i })
  exact hf

theorem legal_toFun : Legal (@toFun G κ C κ₁ D) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj D), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → CutMap (x i) (x_1 i)), Plot x_2 → Plot fun i => (x_2 i).toFun from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun I V' hV W' hW f hf => (?_ : Plot fun i => (f i).toFun)
  exact hf

@[ext] theorem ext {f g : CutMap V W} (e : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext e

variable (f : CutMap V W)

def map (X : V.Flag) : W.Flag :=
  X.zip (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_toFun J_1) (legal_auto V J_1)) (legal_auto W J_1)) (legal_auto f J_1)) (Plot.app (Plot.asLegal a J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) X (fun x _ => f x) ⟨fun h _ => f.mono h, f.bot, f.top⟩

set_option maxRecDepth 100000 in
theorem legal_map : Legal (@map G κ C κ₁ D) := by unfold map; (set_option backward.isDefEq.respectTransparency false in
                                                                        let q6 := C.zoneSpace
                                                                        let q11 := Space.prod (internalSpace Dyn) (Space.prod D.zoneSpace D.zoneSpace)
                                                                        let q16 := Space.hom q6 D.zoneSpace
                                                                        have q99 := fun {q88 : HX.Obj C} {q89 : HX.Obj D} (q90 : CutMap q88 q89) =>
                                                                          have q97 := (fun {q91 : Obj.Sub q88} {q92 : Obj.Sub q88} {q93 : Obj.Sub q88} {q94 : Obj.Sub q88} (q95 : q91 ≤ q93) (q96 : q92 ≤ q94) =>
                                                                          @mono _ _ _ κ₁ D _ q89 q90 _ _ q95 :); (Obj.Flag.ZipOK.mk @q97 (@bot G κ C κ₁ D q88 q89 q90) (@top G κ C κ₁ D q88 q89 q90) :)
                                                                        have q122 := fun {q100 : HX.Obj C} {q101 : HX.Obj D} (q102 : CutMap q100 q101) (q103 : Probe) => have q120 := (fun (q104 : Probe) (q105 : NSA.Obj.El
                                                                          (Arr q104.obj q103.obj)) (q106 : NSA.Obj.El q104.obj → Obj.Sub q100) (q107 : Plot q106) => have q118 := (fun (q108 : Probe) (q109 : NSA.Obj.El
                                                                          (Arr q108.obj q104.obj)) (q110 : NSA.Obj.El q108.obj → Obj.Sub q100) (q111 : Plot q110) => have q112 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q100 q108 :);
                                                                          have q113 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₁ D) q101 q108 :); have q114 := (Plot.app (Plot.app (@legal_toFun G κ C κ₁ D q108) q112) q113 :);
                                                                          have q115 := (@legal_auto _ _ _ (@instAllLegal G κ C κ₁ D q100 q101) q102 q108 :); have q116 := (Plot.app (@legal_ieval_const q108.obj q104.obj q109 q108)
                                                                          (plot_id q108) :); (Plot.app (Plot.app q114 q115) (Plot.app (Plot.asLegal q107 q108) q116) :) :); (@plot_fun q104 (fun i => Obj.Sub q100) (fun i x =>
                                                                          Obj.Sub q101) q6 D.zoneSpace (fun i => Obj.Sub.instLawZoneSpace) (fun i x => Obj.Sub.instLawZoneSpace) (fun i x => q102.toFun (q106 i)) q118 :) :);
                                                                          (@plot_fun q103 (fun i => Obj.Sub q100) (fun i x => Obj.Sub q100 → Obj.Sub q101) q6 q16 (fun i => Obj.Sub.instLawZoneSpace) (fun i x => instLawForallHom)
                                                                             (fun i x x_1 => q102.toFun x) q120 :)
                                                                        let q127 := Space.hom q16 (Space.hom (Obj.Flag.space C) (Obj.Flag.space D))
                                                                        exact fun (q1 : Probe) => have q129 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q126 := (fun
                                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HX.Obj D) (q10 : Plot q9) => have q124 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                          (Arr q12.obj q7.obj)) (q14 : (j : NSA.Obj.El q12.obj) → CutMap (q4 (ieval q8 (ieval q13 j))) (q9 (ieval q13 j))) (q15 : Plot q14) => have q87 := (fun (q17 : Probe)
                                                                          (q18 : NSA.Obj.El (Arr q17.obj q12.obj)) (q19 : (j : NSA.Obj.El q17.obj) → Obj.Flag (q4 (ieval q8 (ieval q13 (ieval q18 j))))) (q20 : Plot q19) =>
                                                                          have q21 := (Plot.app (@legal_ieval_const q17.obj q12.obj q18 q17) (plot_id q17) :); have q22 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q17) q21 :);
                                                                          have q23 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q17) q22 :); have q24 := (Plot.app (@Obj.Flag.legal_zip G κ C κ C κ₁ D q17) (Plot.app
                                                                          (Plot.asLegal q5 q17) q23) :); have q25 := (Plot.app q24 (Plot.app (Plot.asLegal q5 q17) q23) :); have q26 := (Plot.app q25 (Plot.app (Plot.asLegal q10 q17) q22) :);
                                                                          have q46 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q17.obj)) (q29 : (j : NSA.Obj.El q27.obj) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q18
                                                                          (ieval q28 j)))))) (q30 : Plot q29) => have q44 := (fun (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q27.obj)) (q33 : (j : NSA.Obj.El q31.obj) → Obj.Sub (q4 (ieval q8
                                                                          (ieval q13 (ieval q18 (ieval q28 (ieval q32 j))))))) (q34 : Plot q33) => have q35 := (Plot.app (@legal_ieval_const q31.obj q27.obj q32 q31) (plot_id q31) :);
                                                                          have q36 := (Plot.app (@legal_ieval_const q27.obj q17.obj q28 q31) q35 :); have q37 := (Plot.app (@legal_ieval_const q17.obj q12.obj q18 q31) q36 :);
                                                                          have q38 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q31) q37 :); have q39 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q31) q38 :);
                                                                          have q40 := (Plot.app (@legal_toFun G κ C κ₁ D q31) (Plot.app (Plot.asLegal q5 q31) q39) :); have q41 := (Plot.app q40 (Plot.app (Plot.asLegal q10 q31) q38) :);
                                                                          have q42 := (Plot.app q41 (Plot.app (Plot.asLegal q15 q31) q37) :); (Plot.app q42 (Plot.app (Plot.asLegal q30 q31) q35) :) :); (@plot_fun q27 (fun i => Obj.Sub (q4
                                                                          (ieval q8 (ieval q13 (ieval q18 (ieval q28 i)))))) (fun i x => Obj.Sub (q9 (ieval q13 (ieval q18 (ieval q28 i))))) q6 D.zoneSpace (fun i => Obj.Sub.instLawZoneSpace)
                                                                          (fun i x => Obj.Sub.instLawZoneSpace) (fun i x => (q14 (ieval q18 (ieval q28 i))).toFun (q29 i)) q44 :) :); have q47 := (@plot_fun q17 (fun i => Obj.Sub (q4 (ieval q8
                                                                          (ieval q13 (ieval q18 i))))) (fun i x => Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q18 i)))) → Obj.Sub (q9 (ieval q13 (ieval q18 i)))) q6 q16 (fun i =>
                                                                          Obj.Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x x_1 => (q14 (ieval q18 i)).toFun x) q46 :);
                                                                          have q60 : (∀ (q48 : NSA.Obj.El q17.obj), Obj.Flag.ZipOK fun (x y : Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q18 q48))))) => (q14 (ieval q18 q48)).toFun x) := (fun
                                                                          (q48 : NSA.Obj.El q17.obj) => let q50 := (q4 (ieval q8 (ieval q13 (ieval q18 q48))) :); let q56 := (q9 (ieval q13 (ieval q18 q48)) :);
                                                                          have q58 := (fun {q49 : Obj.Sub q50} {q51 : Obj.Sub q50} {q52 : Obj.Sub q50} {q53 : Obj.Sub q50} (q54 : q49 ≤ q52) (q55 : q51 ≤ q53) => @mono _ _ _ κ₁ D _ q56 (q14
                                                                          (ieval q18 q48)) _ _ q54 :); (Obj.Flag.ZipOK.mk @q58 (@bot G κ C κ₁ D q50 q56 (q14 (ieval q18 q48))) (@top G κ C κ₁ D q50 q56 (q14 (ieval q18 q48))) :) :);
                                                                          have q61 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q26 q20) q20) q47) q60 (@plot_proof q17 _ q60) :);
                                                                          have q85 : (∀ (q62 : NSA.Obj.El q17.obj) (q63 : Probe), Plot fun (i : NSA.Obj.El q63.obj) (x x_1 : Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q18 q62))))) => (q14
                                                                            (ieval q18 q62)).toFun x) := (fun (q62 : NSA.Obj.El q17.obj) => let q67 := (q4 (ieval q8 (ieval q13 (ieval q18 q62))) :); let q74 := (q9 (ieval q13
                                                                          (ieval q18 q62)) :); (fun (q63 : Probe) => have q82 := (fun (q64 : Probe) (q65 : NSA.Obj.El (Arr q64.obj q63.obj)) (q66 : NSA.Obj.El q64.obj → Obj.Sub q67)
                                                                          (q68 : Plot q66) => have q80 := (fun (q69 : Probe) (q70 : NSA.Obj.El (Arr q69.obj q64.obj)) (q71 : NSA.Obj.El q69.obj → Obj.Sub q67) (q72 : Plot q71) =>
                                                                          have q73 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q67 q69 :); have q75 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₁ D) q74 q69 :); have q76 := (Plot.app
                                                                          (Plot.app (@legal_toFun G κ C κ₁ D q69) q73) q75 :); have q77 := (@legal_auto _ _ _ (@instAllLegal G κ C κ₁ D q67 q74) (q14 (ieval q18 q62)) q69 :);
                                                                          have q78 := (Plot.app (@legal_ieval_const q69.obj q64.obj q70 q69) (plot_id q69) :); (Plot.app (Plot.app q76 q77) (Plot.app (Plot.asLegal q68 q69) q78) :) :);
                                                                          (@plot_fun q64 (fun i => Obj.Sub q67) (fun i x => Obj.Sub q74) q6 D.zoneSpace (fun i => Obj.Sub.instLawZoneSpace) (fun i x => Obj.Sub.instLawZoneSpace) (fun i x =>
                                                                          (q14 (ieval q18 q62)).toFun (q66 i)) q80 :) :); (@plot_fun q63 (fun i => Obj.Sub q67) (fun i x => Obj.Sub q67 → Obj.Sub q74) q6 q16 (fun i =>
                                                                          Obj.Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x x_1 => (q14 (ieval q18 q62)).toFun x) q82 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q61 q85
                                                                          (@plot_proof q17 _ q85) :) :); (@plot_fun q12 (fun i => Obj.Flag (q4 (ieval q8 (ieval q13 i)))) (fun i x => Obj.Flag (q9 (ieval q13 i))) (Obj.Flag.space C)
                                                                          (Obj.Flag.space D) (fun i => Obj.Flag.instLawSpace) (fun i x => Obj.Flag.instLawSpace) (fun i X => Obj.Flag.zip X X (fun x x_1 => (q14 i).toFun x) (q99 (q14 i)) (q122
                                                                          (q14 i))) q87 :) :); (@plot_fun q7 (fun i => CutMap (q4 (ieval q8 i)) (q9 i)) (fun i x => Obj.Flag (q4 (ieval q8 i)) → Obj.Flag (q9 i)) q16 (Space.hom
                                                                          (Obj.Flag.space C) (Obj.Flag.space D)) (fun i => instLawHomZoneSpace) (fun i x => instLawForallHom) (fun i f X => Obj.Flag.zip X X (fun x x_1 => f.toFun x) (q99 f)
                                                                          (q122 f)) q124 :) :); (@plot_fun q2 (fun i => HX.Obj D) (fun i x => CutMap (q4 i) x → Obj.Flag (q4 i) → Obj.Flag x) q11 q127 (fun i =>
                                                                          Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {W} f X => Obj.Flag.zip X X (fun x x_1 => f.toFun x) (q99 f) (q122 f)) q126 :) :);
                                                                          (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {W : HX.Obj D} → CutMap x W → Obj.Flag x → Obj.Flag W) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                             (Space.prod.{2, 2} q6 q6)) (Space.hom q11 q127) (fun i => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} {W} f X =>
                                                                             Obj.Flag.zip X X (fun x x_1 => f.toFun x) (q99 f) (q122 f)) q129 :))

@[simp] theorem cut_map (X : V.Flag) (t) : (f.map X).cut t = f (X.cut t) := rfl

theorem map_mono : Monotone f.map := fun _ _ h t => f.mono (h t)

@[simp] theorem map_const (a ma) : f.map (V.const a ma) = W.const a ma := by
  ext1; simp; split <;> simp

@[simp] theorem map_zero : f.map 0 = 0 := f.map_const _ _

def id (V : C.Obj) : CutMap V V :=
  ⟨fun x => x,monotone_id,rfl,rfl,by exact fun I => plot_fun fun J r x a => a⟩

@[simp] theorem id_apply (x : V.Sub) : id V x = x := rfl
@[simp] theorem id_map (X : V.Flag) : (id V).map X = X := rfl

def comp (g : CutMap W U) (f : CutMap V W) : CutMap V U :=
  ⟨fun x => g (f x), g.mono.comp f.mono, by simp, by simp, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_toFun J) (legal_auto W J)) (legal_auto U J)) (legal_auto g J)) (Plot.app (Plot.app (Plot.app
    (Plot.app (legal_toFun J) (legal_auto V J)) (legal_auto W J)) (legal_auto f J)) a)⟩

theorem legal_id : Legal (@id G κ C) := by unfold id; (set_option backward.isDefEq.respectTransparency false in
                                                                let q6 := C.zoneSpace
                                                                have q39 := fun (q37 : HX.Obj C) => @monotone_id (Obj.Sub q37) Obj.Sub.instPartialOrder.toPreorder
                                                                have q41 := fun (q40 : HX.Obj C) => @rfl (Obj.Sub q40) ⊥
                                                                have q43 := fun (q42 : HX.Obj C) => @rfl (Obj.Sub q42) ⊤
                                                                have q52 := fun (q44 : HX.Obj C) (q45 : Probe) => have q50 := (fun (q46 : Probe) (q47 : NSA.Obj.El (Arr q46.obj q45.obj)) (q48 : NSA.Obj.El q46.obj → Obj.Sub q44)
                                                                  (q49 : Plot q48) => q49 :); (@plot_fun q45 (fun i => Obj.Sub q44) (fun i x => Obj.Sub q44) q6 q6 (fun i => Obj.Sub.instLawZoneSpace) (fun i x => Obj.Sub.instLawZoneSpace)
                                                                                                 (fun i x => x) q50 :)
                                                                exact fun (q1 : Probe) => have q36 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q7 := (Plot.app
                                                                  (Plot.app (@legal_mk G κ C κ C q2) q5) q5 :); have q12 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : (j : NSA.Obj.El q8.obj) → Obj.Sub (q4 (ieval q9 j)))
                                                                  (q11 : Plot q10) => q11 :); have q13 := (@plot_fun q2 (fun i => Obj.Sub (q4 i)) (fun i x => Obj.Sub (q4 i)) q6 q6 (fun i => Obj.Sub.instLawZoneSpace) (fun i x =>
                                                                  Obj.Sub.instLawZoneSpace) (fun i x => x) q12 :); have q16 := (fun (q14 : NSA.Obj.El q2.obj) => @monotone_id (Obj.Sub (q4 q14)) Obj.Sub.instPartialOrder.toPreorder :);
                                                                  have q17 := (@plot_proof _ (fun (i : NSA.Obj.El q2.obj) => Monotone fun (x : Obj.Sub (q4 i)) => x) q16 :); have q18 := (@Plot.app _ _ _ _ _ _ _ _
                                                                  (Plot.app q7 q13) q16 q17 :); have q20 := (fun (q19 : NSA.Obj.El q2.obj) => @rfl (Obj.Sub (q4 q19)) ⊥ :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q18 q20 (plot_proof q20) :);
                                                                  have q23 := (fun (q22 : NSA.Obj.El q2.obj) => @rfl (Obj.Sub (q4 q22)) ⊤ :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 q23 (plot_proof q23) :); have q34 := (fun
                                                                  (q25 : NSA.Obj.El q2.obj) => fun (q26 : Probe) => have q31 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj)) (q29 : NSA.Obj.El q27.obj → Obj.Sub (q4 q25))
                                                                  (q30 : Plot q29) => q30 :); (@plot_fun q26 (fun i => Obj.Sub (q4 q25)) (fun i x => Obj.Sub (q4 q25)) q6 q6 (fun i => Obj.Sub.instLawZoneSpace) (fun i x =>
                                                                  Obj.Sub.instLawZoneSpace) (fun i x => x) q31 :) :); have q35 := (@plot_proof _ (fun (i : NSA.Obj.El q2.obj) => Legal fun (x : Obj.Sub (q4 i)) => x) q34 :);
                                                                  (@Plot.app _ _ _ _ _ _ _ _ q24 q34 q35 :) :); (@plot_fun q1 (fun i => HX.Obj C) (fun i x => CutMap x x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                                   (Space.prod.{2, 2} q6 q6)) (Space.hom q6 q6) (fun i => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                                                                   instLawHomZoneSpace) (fun i V => { toFun := fun x => x, mono := q39 V, bot := q41 V, top := q43 V, legal := q52 V }) q36 :))
set_option maxRecDepth 100000 in
theorem legal_comp : Legal (@comp G κ C κ₁ D κ₂ E) := by unfold comp; (set_option backward.isDefEq.respectTransparency false in
                                                                                let q6 := C.zoneSpace
                                                                                let q11 := Space.prod (internalSpace Dyn) (Space.prod D.zoneSpace D.zoneSpace)
                                                                                let q16 := E.zoneSpace
                                                                                let q17 := Space.prod (internalSpace Dyn) (Space.prod q16 q16)
                                                                                have q99 := fun {q93 : HX.Obj C} {q94 : HX.Obj D} {q95 : HX.Obj E} (q96 : CutMap q94 q95) (q97 : CutMap q93 q94) => Monotone.comp
                                                                                  (@mono G κ₁ D κ₂ E q94 q95 q96) (@mono G κ C κ₁ D q93 q94 q97)
                                                                                have q108 := fun {q100 : HX.Obj C} {q101 : HX.Obj D} {q102 : HX.Obj E} (q103 : CutMap q101 q102) (q104 : CutMap q100 q101) => have q105 := (@congrArg _
                                                                                  (Obj.Sub q102) _ _ q103.toFun (@bot G κ C κ₁ D q100 q101 q104) :); have q106 := (@congrArg _ (Obj.Sub q102 → Prop) _ _ Eq (Eq.trans q105
                                                                                  (@bot G κ₁ D κ₂ E q101 q102 q103)) :); have q107 := (Eq.trans (congrFun' q106 ⊥) (@eq_self (Obj.Sub q102) ⊥) :); (of_eq_true q107 :)
                                                                                have q117 := fun {q109 : HX.Obj C} {q110 : HX.Obj D} {q111 : HX.Obj E} (q112 : CutMap q110 q111) (q113 : CutMap q109 q110) => have q114 := (@congrArg _
                                                                                  (Obj.Sub q111) _ _ q112.toFun (@top G κ C κ₁ D q109 q110 q113) :); have q115 := (@congrArg _ (Obj.Sub q111 → Prop) _ _ Eq (Eq.trans q114
                                                                                  (@top G κ₁ D κ₂ E q110 q111 q112)) :); have q116 := (Eq.trans (congrFun' q115 ⊤) (@eq_self (Obj.Sub q111) ⊤) :); (of_eq_true q116 :)
                                                                                have q138 := fun {q118 : HX.Obj C} {q119 : HX.Obj D} {q120 : HX.Obj E} (q121 : CutMap q119 q120) (q122 : CutMap q118 q119) (q123 : Probe) => have q136 := (fun
                                                                                  (q124 : Probe) (q125 : NSA.Obj.El (Arr q124.obj q123.obj)) (q126 : NSA.Obj.El q124.obj → Obj.Sub q118) (q127 : Plot q126) => have q128 := (@legal_auto _ _ _
                                                                                  (@Obj.instAllLegal G κ₁ D) q119 q124 :); have q129 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₂ E) q120 q124 :); have q130 := (Plot.app (Plot.app
                                                                                  (@legal_toFun G κ₁ D κ₂ E q124) q128) q129 :); have q131 := (@legal_auto _ _ _ (@instAllLegal G κ₁ D κ₂ E q119 q120) q121 q124 :);
                                                                                  have q132 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q118 q124 :); have q133 := (Plot.app (Plot.app (@legal_toFun G κ C κ₁ D q124) q132) q128 :);
                                                                                  have q134 := (@legal_auto _ _ _ (@instAllLegal G κ C κ₁ D q118 q119) q122 q124 :); (Plot.app (Plot.app q130 q131) (Plot.app (Plot.app q133 q134) q127) :) :);
                                                                                  (@plot_fun q123 (fun i => Obj.Sub q118) (fun i x => Obj.Sub q120) q6 q16 (fun i => Obj.Sub.instLawZoneSpace) (fun i x => Obj.Sub.instLawZoneSpace) (fun i x =>
                                                                                     q121.toFun (q122.toFun x)) q136 :)
                                                                                let q141 := Space.hom (Space.hom q6 D.zoneSpace) (Space.hom q6 q16)
                                                                                let q144 := Space.hom (Space.hom D.zoneSpace q16) q141
                                                                                let q147 := Space.hom q17 q144
                                                                                exact fun (q1 : Probe) => have q149 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                  have q146 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HX.Obj D) (q10 : Plot q9) => have q143 := (fun (q12 : Probe)
                                                                                  (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → HX.Obj E) (q15 : Plot q14) => have q140 := (fun (q18 : Probe) (q19 : NSA.Obj.El
                                                                                  (Arr q18.obj q12.obj)) (q20 : (j : NSA.Obj.El q18.obj) → CutMap (q9 (ieval q13 (ieval q19 j))) (q14 (ieval q19 j))) (q21 : Plot q20) => have q92 := (fun
                                                                                  (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q18.obj)) (q24 : (j : NSA.Obj.El q22.obj) → CutMap (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q23 j))))) (q9
                                                                                  (ieval q13 (ieval q19 (ieval q23 j))))) (q25 : Plot q24) => have q26 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q22) (plot_id q22) :);
                                                                                  have q27 := (Plot.app (@legal_ieval_const q18.obj q12.obj q19 q22) q26 :); have q28 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q22) q27 :);
                                                                                  have q29 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q22) q28 :); have q30 := (Plot.app (@legal_mk G κ C κ₂ E q22) (Plot.app
                                                                                  (Plot.asLegal q5 q22) q29) :); have q31 := (Plot.app q30 (Plot.app (Plot.asLegal q15 q22) q27) :); have q47 := (fun (q32 : Probe) (q33 : NSA.Obj.El
                                                                                  (Arr q32.obj q22.obj)) (q34 : (j : NSA.Obj.El q32.obj) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q23 (ieval q33 j))))))) (q35 : Plot q34) =>
                                                                                  have q36 := (Plot.app (@legal_ieval_const q32.obj q22.obj q33 q32) (plot_id q32) :); have q37 := (Plot.app
                                                                                  (@legal_ieval_const q22.obj q18.obj q23 q32) q36 :); have q38 := (Plot.app (@legal_ieval_const q18.obj q12.obj q19 q32) q37 :); have q39 := (Plot.app
                                                                                  (@legal_ieval_const q12.obj q7.obj q13 q32) q38 :); have q40 := (Plot.app (@legal_toFun G κ₁ D κ₂ E q32) (Plot.app (Plot.asLegal q10 q32) q39) :);
                                                                                  have q41 := (Plot.app q40 (Plot.app (Plot.asLegal q15 q32) q38) :); have q42 := (Plot.app q41 (Plot.app (Plot.asLegal q21 q32) q37) :); have q43 := (Plot.app
                                                                                  (@legal_ieval_const q7.obj q2.obj q8 q32) q39 :); have q44 := (Plot.app (@legal_toFun G κ C κ₁ D q32) (Plot.app (Plot.asLegal q5 q32) q43) :);
                                                                                  have q45 := (Plot.app q44 (Plot.app (Plot.asLegal q10 q32) q39) :); have q46 := (Plot.app q45 (Plot.app (Plot.asLegal q25 q32) q36) :); (Plot.app q42
                                                                                  (Plot.app q46 q35) :) :); have q48 := (@plot_fun q22 (fun i => Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q23 i)))))) (fun i x => Obj.Sub (q14
                                                                                  (ieval q19 (ieval q23 i)))) q6 q16 (fun i => Obj.Sub.instLawZoneSpace) (fun i x => Obj.Sub.instLawZoneSpace) (fun i x => (q20 (ieval q23 i)).toFun
                                                                                  ((q24 i).toFun x)) q47 :); have q52 := (fun (q49 : NSA.Obj.El q22.obj) => have q50 := (@mono G κ₁ D κ₂ E (q9 (ieval q13 (ieval q19 (ieval q23 q49)))) (q14
                                                                                  (ieval q19 (ieval q23 q49))) (q20 (ieval q23 q49)) :); have q51 := (@mono G κ C κ₁ D (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q23 q49))))) (q9 (ieval q13
                                                                                  (ieval q19 (ieval q23 q49)))) (q24 q49) :); (Monotone.comp q50 q51 :) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q31 q48) q52
                                                                                  (@plot_proof q22 _ q52) :); have q60 := (fun (q54 : NSA.Obj.El q22.obj) => have q55 := (@bot G κ C κ₁ D (q4 (ieval q8 (ieval q13 (ieval q19
                                                                                  (ieval q23 q54))))) (q9 (ieval q13 (ieval q19 (ieval q23 q54)))) (q24 q54) :); have q56 := (@congrArg _ (Obj.Sub (q14 (ieval q19 (ieval q23 q54)))) _ _ ((q20
                                                                                  (ieval q23 q54)).toFun) q55 :); have q57 := (@bot G κ₁ D κ₂ E (q9 (ieval q13 (ieval q19 (ieval q23 q54)))) (q14 (ieval q19 (ieval q23 q54))) (q20
                                                                                  (ieval q23 q54)) :); have q58 := (@congrArg _ (Obj.Sub (q14 (ieval q19 (ieval q23 q54))) → Prop) _ _ Eq (Eq.trans q56 q57) :); have q59 := (@eq_self (Obj.Sub
                                                                                  (q14 (ieval q19 (ieval q23 q54)))) ⊥ :); (of_eq_true (Eq.trans (congrFun' q58 ⊥) q59) :) :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ q53 q60
                                                                                  (@plot_proof q22 _ q60) :); have q68 := (fun (q62 : NSA.Obj.El q22.obj) => have q63 := (@top G κ C κ₁ D (q4 (ieval q8 (ieval q13 (ieval q19
                                                                                  (ieval q23 q62))))) (q9 (ieval q13 (ieval q19 (ieval q23 q62)))) (q24 q62) :); have q64 := (@congrArg _ (Obj.Sub (q14 (ieval q19 (ieval q23 q62)))) _ _ ((q20
                                                                                  (ieval q23 q62)).toFun) q63 :); have q65 := (@top G κ₁ D κ₂ E (q9 (ieval q13 (ieval q19 (ieval q23 q62)))) (q14 (ieval q19 (ieval q23 q62))) (q20
                                                                                  (ieval q23 q62)) :); have q66 := (@congrArg _ (Obj.Sub (q14 (ieval q19 (ieval q23 q62))) → Prop) _ _ Eq (Eq.trans q64 q65) :); have q67 := (@eq_self (Obj.Sub
                                                                                  (q14 (ieval q19 (ieval q23 q62)))) ⊤ :); (of_eq_true (Eq.trans (congrFun' q66 ⊤) q67) :) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ q61 q68
                                                                                  (@plot_proof q22 _ q68) :); have q90 : (∀ (q70 : NSA.Obj.El q22.obj) (q71 : Probe), Plot fun (i : NSA.Obj.El q71.obj) (x : Obj.Sub (q4 (ieval q8 (ieval q13
                                                                                                                (ieval q19 (ieval q23 q70)))))) => (q20 (ieval q23 q70)).toFun ((q24 q70).toFun x)) := (fun (q70 : NSA.Obj.El q22.obj) =>
                                                                                  let q75 := (ieval q13 (ieval q19 (ieval q23 q70)) :); let q76 := (q4 (ieval q8 q75) :); let q79 := (q14 (ieval q19 (ieval q23 q70)) :); (fun (q71 : Probe) =>
                                                                                  have q87 := (fun (q72 : Probe) (q73 : NSA.Obj.El (Arr q72.obj q71.obj)) (q74 : NSA.Obj.El q72.obj → Obj.Sub q76) (q77 : Plot q74) =>
                                                                                  have q78 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₁ D) (q9 q75) q72 :); have q80 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₂ E) q79 q72 :);
                                                                                  have q81 := (Plot.app (Plot.app (@legal_toFun G κ₁ D κ₂ E q72) q78) q80 :); have q82 := (@legal_auto _ _ _ (@instAllLegal G κ₁ D κ₂ E (q9 q75) q79) (q20
                                                                                  (ieval q23 q70)) q72 :); have q83 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q76 q72 :); have q84 := (Plot.app (Plot.app
                                                                                  (@legal_toFun G κ C κ₁ D q72) q83) q78 :); have q85 := (@legal_auto _ _ _ (@instAllLegal G κ C κ₁ D q76 (q9 q75)) (q24 q70) q72 :); (Plot.app
                                                                                  (Plot.app q81 q82) (Plot.app (Plot.app q84 q85) q77) :) :); (@plot_fun q71 (fun i => Obj.Sub q76) (fun i x => Obj.Sub q79) q6 q16 (fun i =>
                                                                                  Obj.Sub.instLawZoneSpace) (fun i x => Obj.Sub.instLawZoneSpace) (fun i x => (q20 (ieval q23 q70)).toFun ((q24 q70).toFun x)) q87 :) :) :);
                                                                                  (@Plot.app _ _ _ _ _ _ _ _ q69 q90 (@plot_proof q22 _ q90) :) :); (@plot_fun q18 (fun i => CutMap (q4 (ieval q8 (ieval q13 (ieval q19 i)))) (q9 (ieval q13
                                                                                  (ieval q19 i)))) (fun i x => CutMap (q4 (ieval q8 (ieval q13 (ieval q19 i)))) (q14 (ieval q19 i))) (Space.hom q6 D.zoneSpace) (Space.hom q6 q16) (fun i =>
                                                                                  instLawHomZoneSpace) (fun i x => instLawHomZoneSpace) (fun i f =>
                                                                                  { toFun := fun x => (q20 i).toFun (f.toFun x), mono := q99 (q20 i) f, bot := q108 (q20 i) f, top := q117 (q20 i) f, legal := q138 (q20 i) f }) q92 :) :);
                                                                                  (@plot_fun q12 (fun i => CutMap (q9 (ieval q13 i)) (q14 i)) (fun i x => CutMap (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) → CutMap (q4 (ieval q8
                                                                                  (ieval q13 i))) (q14 i)) (Space.hom D.zoneSpace q16) q141 (fun i => instLawHomZoneSpace) (fun i x => instLawForallHom) (fun i g f =>
                                                                                  { toFun := fun x => g.toFun (f.toFun x), mono := q99 g f, bot := q108 g f, top := q117 g f, legal := q138 g f }) q140 :) :); (@plot_fun q7 (fun i => HX.Obj E)
                                                                                  (fun i x => CutMap (q9 i) x → CutMap (q4 (ieval q8 i)) (q9 i) → CutMap (q4 (ieval q8 i)) x) q17 q144 (fun i => Obj.instLawProdInternalSpaceDynZoneSpace)
                                                                                  (fun i x => instLawForallHom) (fun i {U} g f =>
                                                                                  { toFun := fun x => g.toFun (f.toFun x), mono := q99 g f, bot := q108 g f, top := q117 g f, legal := q138 g f }) q143 :) :); (@plot_fun q2 (fun i => HX.Obj D)
                                                                                  (fun i x => {U : HX.Obj E} → CutMap x U → CutMap (q4 i) x → CutMap (q4 i) U) q11 q147 (fun i => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                                  instLawForallHom) (fun i {W} {U} g f =>
                                                                                  { toFun := fun x => g.toFun (f.toFun x), mono := q99 g f, bot := q108 g f, top := q117 g f, legal := q138 g f }) q146 :) :);
                                                                                  (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {W : HX.Obj D} → {U : HX.Obj E} → CutMap W U → CutMap x W → CutMap x U)
                                                                                     (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6)) (Space.hom q11 q147) (fun i => Obj.instLawProdInternalSpaceDynZoneSpace)
                                                                                     (fun i x => instLawForallHom) (fun i {V} {W} {U} g f =>
                                                                                     { toFun := fun x => g.toFun (f.toFun x), mono := q99 g f, bot := q108 g f, top := q117 g f, legal := q138 g f }) q149 :))

variable (g : CutMap W U)
@[simp] theorem comp_apply (x : V.Sub) : (g.comp f) x = g (f x) := rfl
@[simp] theorem comp_map (X : V.Flag) : (g.comp f).map X = g.map (f.map X) := rfl

end CutMap
namespace Obj.Flag
variable {X : V.Flag}

theorem On.map (hx : X.On s) (f : CutMap V W) : (f.map X).On s := hx.zip hx
theorem Within.map (hx : X.Within a b) (f : CutMap V W) : (f.map X).Within a b := hx.zip hx

def boxCuts (X : V.Flag) (f : V.Sub → W.Sub) (a b t : ℝˢ) : W.Sub :=
  if b < t then ⊥ else if t ≤ a then ⊤ else f (X.cut t)

theorem legal_boxCuts : Legal (@boxCuts G κ C κ₁ D) := by unfold boxCuts; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                            plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2)
                                                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_6) (Plot.app (Plot.asLegal a_5 J_6)
                                                            (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) a_6)) (Plot.app (Sub.legal_bot J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
                                                            (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (plot_ite
  (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_6) a_6)
  (Plot.app (Plot.asLegal a_4 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (Sub.legal_top J_6) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.app (Plot.asLegal a_3 J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app (Plot.app (Plot.app (legal_cut J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6)
  (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app
  (Plot.asLegal a_2 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) a_6)))

theorem On.boxCuts (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s)
    (f : V.Sub → W.Sub) (m : Monotone f) :
    Grained (X.boxCuts f a b) s := by
  unfold Flag.boxCuts
  constructor
  · intro t u h
    split
    · exact bot_le
    next nt =>
      rw [if_neg (not_lt.mpr (h _ hb (not_lt.mp nt)))]
      split
      · rw [if_pos (h _ ha ‹_›)]
      · split
        · exact le_top
        · exact m (hx.le h)
  · intro t h
    rw [if_neg (not_lt.mpr (h _ hb)),if_pos (h _ ha)]
  · intro t h
    rw [if_pos (h _ hb)]

/-- Apply any monotone function to cuts, clipping to
[a,b]; constant b when a > b. -/
def boxMap (X : V.Flag) (f : V.Sub → W.Sub) (a b : ℝˢ)
    (m : Monotone f) (l : Legal f)
    (ma : G.Mod a) (mb : G.Mod b) : W.Flag :=
  ⟨X.boxCuts f a b, by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_boxCuts I) (legal_auto V I)) (legal_auto W I)) (legal_auto X I)) (l I)) (legal_auto a I)) (legal_auto b I),
    let ⟨s,h⟩ := X.grain
    ⟨s ∪ (.single a ma ∪ .single b mb),
      (h.mono Grain.subset_union_left).boxCuts (by simp) (by simp) f m⟩⟩

theorem On.boxMap (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s)
    {f : V.Sub → W.Sub} {m l ma mb} :
    (X.boxMap f a b m l ma mb).On s := hx.boxCuts ha hb f m

@[simp] theorem cut_boxMap {f : V.Sub → W.Sub} {m l ma mb t} :
    (X.boxMap f a b m l ma mb).cut t =
      if b < t then ⊥ else if t ≤ a then ⊤ else f (X.cut t) := rfl

theorem within_boxMap {f : V.Sub → W.Sub} {m l ma mb} (h : a ≤ b) :
    (X.boxMap f a b m l ma mb).Within a b where
  low k := by rw [cut_boxMap,if_neg (not_lt.mpr (k.trans h)),if_pos k]
  high k := by rw [cut_boxMap,if_pos k]

theorem legal_boxMap : Legal (@boxMap G κ C κ₁ D) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HX.Obj D), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Obj.Sub (x i) → Obj.Sub
    (x_1 i)), Plot x_3 → ∀ (x_4 : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot x_4 → ∀ (x_5 : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot x_5 → ∀ (x_6 : ∀ (i : NSA.Obj.El ↑I), Monotone
    (x_3 i)), Plot x_6 → ∀ (x_7 : ∀ (i : NSA.Obj.El ↑I), Legal (x_3 i)), Plot x_7 → ∀ (x_8 : ∀ (i : NSA.Obj.El ↑I), Scale.Mod G (x_4 i)), Plot x_8 → ∀ (x_9 : ∀ (i : NSA.Obj.El ↑I), Scale.Mod G (x_5 i)), Plot x_9 → Plot fun i => boxMap
    (x_2 i) (x_3 i) (x_4 i) (x_5 i) (x_6 i) (x_7 i) (x_8 i) (x_9 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
    fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 => plot_fun fun J_8 r_7 x_8 a_8 => plot_fun fun J_9 r_8 x_9 a_9 => h J_9 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5
    (ieval r_6 (ieval r_7 (ieval r_8 j)))))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_1
    (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex a_1 r_1) r_2) r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j)))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex a_3 r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_4 r_4) r_5) r_6) r_7) r_8) (fun j =>
    x_5 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_5 r_5) r_6) r_7) r_8) (fun j => x_6 (ieval r_6 (ieval r_7 (ieval r_8 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex a_6 r_6) r_7) r_8) (fun j => x_7 (ieval r_7 (ieval r_8 j))) (Plot.reindex (Plot.reindex a_7 r_7) r_8) (fun j => x_8 (ieval r_8 j)) (Plot.reindex a_8 r_8) x_9 a_9
  refine fun I v hv w hw x hx f hf y hy z hz m hm l hl my hmy mz hmz => (?_ : Plot fun i => boxMap (x i) (f i) (y i) (z i) (m i) (l i) (my i) (mz i))
  obtain ⟨r,_,h⟩ := grains hx.asLegal
  refine plot_of (ls := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Grain.legal_union J) (Plot.app (‹Legal r› J) a)) (Plot.app (Plot.app (Grain.legal_union J) (Plot.app (Plot.app (Grain.legal_single J) (Plot.app
    (Plot.asLegal hy J) a)) (plot_proof fun i => my (x i)))) (Plot.app (Plot.app (Grain.legal_single J) (Plot.app (Plot.asLegal hz J) a)) (plot_proof fun i => mz (x i))))) (fun i => r i ∪ (.single _ (my i) ∪ .single _ (mz i))) (fun i =>
    ((h i).mono Grain.subset_union_left).boxMap (by simp) (by simp)) ?_
  simp only [boxMap]
  exact Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_boxCuts I) hv) hw) hx) hf) hy) hz

end Obj.Flag

namespace Obj.Sub

/-- Binary flag, score 1 on x, 0 on quotient. -/
def flag (x : V.Sub) :=
  (0 : V.Flag).boxMap (l := by exact fun I => plot_fun fun J r x_1 a => legal_auto x J)
                     (ma := by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                      exact Classical.byContradiction q5)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                      let q4 := Tropic.Step.one q3
                      let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                      have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _
                        (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                      exact Classical.byContradiction q7)) (fun _ => x) 0 1 (fun _ _ _ => le_rfl)

set_option maxRecDepth 100000 in
theorem legal_flag : Legal (@flag G κ C) := by unfold flag; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q6 := C.zoneSpace
                                                                      have q48 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q49 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }
                                                                      let q50 := Tropic.Step.one q49
                                                                      have q52 := fun (q47 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q49 (Scale.v G) (Tropic.Step.zero q49) q50 q47 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q49))
                                                                      let q57 : (Tropic.Basis q49) := { base := 3, env := fun h => q50 }
                                                                      have q59 := fun (q56 : ¬Scale.Mod G 1) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q49 q57 0 q50 3 rfl rfl) _ _
                                                                        (Tropic.spot_intro q49 q57 0 q50 3 rfl rfl) q56 (Tropic.Step.cmp_z q49 (Scale.v G) q50 q50 q56) _ (Tropic.Mag.zero q49 q57 (Scale.v G))
                                                                        (@Tropic.checked q49 q57 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
                                                                      have q69 := fun {q63 : HX.Obj C} (q64 : Obj.Sub q63) (q65 : Obj.Sub q63) (q66 : Obj.Sub q63) (q67 : q65 ≤ q66) => @le_rfl (Obj.Sub q63) instPartialOrder.toPreorder
                                                                        ((fun x => q64) q65)
                                                                      have q80 := fun {q70 : HX.Obj C} (q71 : Obj.Sub q70) (q72 : Probe) => have q78 := (fun (q73 : Probe) (q74 : NSA.Obj.El (Arr q73.obj q72.obj))
                                                                        (q75 : NSA.Obj.El q73.obj → Obj.Sub q70) (q76 : Plot q75) => @legal_auto _ _ _ (@instAllLegal G κ C q70) q71 q73 :);
                                                                        (@plot_fun q72 (fun i => Obj.Sub q70) (fun i x => Obj.Sub q70) q6 q6 (fun i => instLawZoneSpace) (fun i x => instLawZoneSpace) (fun i x => q71) q78 :)
                                                                      have q81 := Classical.byContradiction q52
                                                                      have q82 := Classical.byContradiction q59
                                                                      exact fun (q1 : Probe) => have q84 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q62 := (fun
                                                                        (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Obj.Sub (q4 (ieval q8 j))) (q10 : Plot q9) => have q11 := (Plot.app
                                                                        (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q12 := (Plot.app (@Flag.legal_boxMap G κ C κ C q7) (Plot.app (Plot.asLegal q5 q7) q11) :);
                                                                        have q13 := (Plot.app (@Flag.legal_zero G κ C q7) (Plot.app (Plot.asLegal q5 q7) q11) :); have q14 := (Plot.app (Plot.app q12 (Plot.app
                                                                        (Plot.asLegal q5 q7) q11)) q13 :); have q20 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q7.obj)) (q17 : (j : NSA.Obj.El q15.obj) → Obj.Sub (q4 (ieval q8
                                                                        (ieval q16 j)))) (q18 : Plot q17) => have q19 := (Plot.app (@legal_ieval_const q15.obj q7.obj q16 q15) (plot_id q15) :); (Plot.app (Plot.asLegal q10 q15) q19 :) :);
                                                                        have q21 := (@plot_fun q7 (fun i => Obj.Sub (q4 (ieval q8 i))) (fun i x => Obj.Sub (q4 (ieval q8 i))) q6 q6 (fun i => instLawZoneSpace) (fun i x => instLawZoneSpace)
                                                                        (fun i x => q9 i) q20 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 0 q7 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 1 q7 :);
                                                                        have q30 := (fun (q24 : NSA.Obj.El q7.obj) => fun (q25 : Obj.Sub (q4 (ieval q8 q24))) (q26 : Obj.Sub (q4 (ieval q8 q24))) (q27 : q25 ≤ q26) => @le_rfl (Obj.Sub (q4
                                                                        (ieval q8 q24))) instPartialOrder.toPreorder ((fun x => q9 q24) q25) :); have q31 := (@plot_proof _ (fun (i : NSA.Obj.El q7.obj) => Monotone fun (x : Obj.Sub (q4
                                                                        (ieval q8 i))) => q9 i) q30 :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q14 q21) q22) q23) q30 q31 :);
                                                                        have q44 : (∀ (q33 : NSA.Obj.El q7.obj) (q34 : Probe), Plot fun (i : NSA.Obj.El q34.obj) (x : Obj.Sub (q4 (ieval q8 q33))) => q9 q33) := (fun
                                                                        (q33 : NSA.Obj.El q7.obj) => let q38 := (q4 (ieval q8 q33) :); (fun (q34 : Probe) => have q41 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q34.obj))
                                                                        (q37 : NSA.Obj.El q35.obj → Obj.Sub q38) (q39 : Plot q37) => @legal_auto _ _ _ (@instAllLegal G κ C q38) (q9 q33) q35 :); (@plot_fun q34 (fun i => Obj.Sub q38)
                                                                        (fun i x => Obj.Sub q38) q6 q6 (fun i => instLawZoneSpace) (fun i x => instLawZoneSpace) (fun i x => q9 q33) q41 :) :) :); have q45 := (@plot_proof _ (fun
                                                                        (i : NSA.Obj.El q7.obj) => (Legal fun (x : Obj.Sub (q4 (ieval q8 i))) => q9 i)) q44 :); have q53 := (fun (q46 : NSA.Obj.El q7.obj) => Classical.byContradiction q52 :);
                                                                        have q54 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q32 q44 q45) q53 (@plot_proof q7 _ q53) :); have q60 := (fun (q55 : NSA.Obj.El q7.obj) =>
                                                                        Classical.byContradiction q59 :); (@Plot.app _ _ _ _ _ _ _ _ q54 q60 (@plot_proof q7 _ q60) :) :); (@plot_fun q2 (fun i => Obj.Sub (q4 i)) (fun i x => Flag (q4 i)) q6
                                                                        (Flag.space C) (fun i => instLawZoneSpace) (fun i x => Flag.instLawSpace) (fun i x => Flag.boxMap 0 (fun x_1 => x) 0 1 (q69 x) (q80 x) q81 q82) q62 :) :);
                                                                        (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Obj.Sub x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6)) (Space.hom q6
                                                                           (Flag.space C)) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} x => Flag.boxMap 0 (fun x_1 => x) 0 1 (q69 x)
                                                                           (q80 x) q81 q82) q84 :))

@[simp] theorem cut_flag (x : V.Sub) (t) :
    x.flag.cut t = if 1 < t then ⊥ else if t ≤ 0 then ⊤ else x := rfl

theorem flag_on (x : V.Sub) (h₀ : 0 ∈ s) (h₁ : 1 ∈ s) :
    x.flag.On s := (Flag.on_zero h₀).boxMap h₀ h₁

theorem flag_within (x : V.Sub) : x.flag.Within 0 1 := Flag.within_boxMap zero_le_one

@[simp] theorem flag_le_flag {x y : V.Sub} : x.flag ≤ y.flag ↔ x ≤ y := by
  constructor
  · intro h; simpa [show ¬ (1 : ℝˢ) ≤ 0 by (set_option backward.isDefEq.respectTransparency false in
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            have q7 := fun (q1 : @Not (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 0))) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (Tropic.Step.one q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :);
                                              (Tropic.Step.pos_one _ (Classical.byContradiction q5) :)
                                            exact Classical.byContradiction q7)] using h 1
  · intro h t; simp only [cut_flag]; split_ifs <;> first | rfl | assumption

@[simp] theorem flag_bot : (⊥ : V.Sub).flag = 0 := by
  ext1; simp only [cut_flag, Flag.cut_zero]; split
  · rw [if_neg (by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                    let q4 := Tropic.Step.one q3
                    have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 qi1 q4) (Tropic.fork q3 1 (fun h => q4) fun h => qi1) }) 0 (Tropic.Op.sub q3 qi1 q4) 7 rfl rfl
                    have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 qi1 q4) (Tropic.fork q3 1 (fun h => q4) fun h => qi1) }) 1 q4 7 rfl rfl
                    have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 qi1 q4) (Tropic.fork q3 1 (fun h => q4) fun h => qi1) }) 2 qi1 7 rfl rfl
                    have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 qi1 q4)
                    have q9 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q8)
                    have q15 := fun (q13 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 qi1 q4)) => @Iff.mp (1 < qi1) _ (Tropic.Op.ltNot q3 q4 qi1) qi2 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 qi1 q4) (@Tropic.Step.sign_cover q3 _ q13))
                    have q16 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 (Classical.byContradiction q15)
                    have q19 := fun (q1 : ¬¬qi1 ≤ 0) => have q11 := (fun (q10 : ¬Tropic.Good q3 true true qi1) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q7 (Classical.byContradiction q11) :);
                      have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) q16 :);
                      (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q9 _ q17) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                    exact Classical.byContradiction q19))]
  · rfl
@[simp] theorem flag_top : (⊤ : V.Sub).flag = V.const (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                      let q4 := Tropic.Step.one q3
                                                      let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                      have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1
                                                        (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                                      exact Classical.byContradiction q7)) 1 := by
  ext1; simp [← not_le]

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
