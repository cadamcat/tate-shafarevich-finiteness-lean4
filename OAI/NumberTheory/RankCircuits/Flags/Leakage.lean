-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Cone
public import OAI.NumberTheory.RankCircuits.Flags.Lift
public import OAI.NumberTheory.RankCircuits.HX.Leak

/-!
# Trace and leakage

Raw lengths in the fine residue (no probability normalization).
`X.over Y`: directed (hinge) L¹ at zero shift.
`X.d₁ Y`: L¹.
`X.leak f Y`: leakage along f.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj} (X Y : V.Flag)

def tr := X.lift Sub.dim

theorem legal_tr : Legal (@tr G κ C) := by unfold tr; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_lift J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                             (plot_id J_1)))) a_1) (Plot.app (Sub.legal_dim J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

def over := X.cross Y Sub.leak

def d₁ := X.over Y + Y.over X

def leak (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  X.cross Y fun x y => (f.image x).leak y

theorem legal_over : Legal (@over G κ C) := by unfold over; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_cross J_2) (Plot.app
                                                 (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2) (Plot.app (Sub.legal_leak J_2) (Plot.app
  (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
theorem legal_d₁ : Legal (@d₁ G κ C) := by unfold d₁; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app (Plot.app
                                             (legal_over J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                             (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2)) (Plot.app (Plot.app (Plot.app (legal_over J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
theorem legal_leak : Legal (@leak G κ C) := by unfold leak; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                 (Plot.app (Plot.app (Plot.app (Plot.app (legal_cross J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                 (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                 (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                 (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4) (plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_6) (Plot.app
  (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))
  (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal a_1 J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6)
  (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (Plot.asLegal a_5 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) a_6)


def overDensity := X.crossDensity Y Sub.leak (by exact fun I => Plot.app (Sub.legal_leak I) (legal_auto V I))

theorem legal_overDensity : Legal (@overDensity G κ C) := by unfold overDensity; (intro I; refine plot_fun ?_; intro J r x p4x; refine plot_fun ?_; intro J_1 r_1 x_1 p4x_1; refine plot_fun ?_; intro J_2 r_2 x_2 p4x_2; refine (Plot.app
                                                                                    (?_ : Plot fun (i : NSA.Obj.El ↑J_2) => crossDensity (x_1 (ieval r_2 i)) (x_2 i) Sub.leak) (?_ : Plot fun
                                                                                    (i : NSA.Obj.El ↑J_2) {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (I : Probe) => (Plot.app (Sub.legal_leak I) (legal_auto V I) :)) :); exact
                                                                                    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_crossDensity J_2) (Plot.app (Plot.asLegal p4x J_2) (Plot.app (legal_ieval_const r_1 J_2) (Plot.app
                                                                                    (legal_ieval_const r_2 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal p4x J_2) (Plot.app (legal_ieval_const r_1 J_2) (Plot.app
                                                                                    (legal_ieval_const r_2 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal p4x_1 J_2) (Plot.app (legal_ieval_const r_2 J_2)
                                                                                    (plot_id J_2) :) :) :) p4x_2 :) (Plot.app (Sub.legal_leak J_2) (Plot.app (Plot.asLegal p4x J_2) (Plot.app (legal_ieval_const r_1 J_2) (Plot.app
                                                                                    (legal_ieval_const r_2 J_2) (plot_id J_2) :) :) :) :) :); exact plot_proof fun i {G} {κ} {C} {V} I => (Plot.app (Sub.legal_leak I) (legal_auto V I) :))

theorem overDensity_val (t) :
    X.overDensity Y t = (X.cut t).leak (Y.cut t) := by
  rw [overDensity,crossDensity_val,Sub.leak_self,sub_zero]

theorem over_layer : X.over Y = (X.overDensity Y).integral :=
  cross_layer ..

def leakDensity (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  X.crossDensity Y (fun x y => (f.image x).leak y) (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_1) (legal_auto W J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
                                                         (Hom.legal_image J_1) (legal_auto V J_1)) (legal_auto W J_1)) (legal_auto f J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) a_1)

set_option maxRecDepth 100000 in
theorem legal_leakDensity : Legal (@leakDensity G κ C) := by unfold leakDensity; (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q6 := C.zoneSpace
                                                                                           let q7 := Space.prod (internalSpace Dyn) (Space.prod q6 q6)
                                                                                           let q51 := Space.witness (internalSpace Dyn)
                                                                                           let q54 := Space.hom q6 q51
                                                                                           have q106 := fun {q83 : HX.Obj C} {q84 : HX.Obj C} (q85 : Hom q83 q84) (q86 : Probe) => have q104 := (fun (q87 : Probe) (q88 : NSA.Obj.El
                                                                                             (Arr q87.obj q86.obj)) (q89 : NSA.Obj.El q87.obj → Obj.Sub q83) (q90 : Plot q89) => have q102 := (fun (q91 : Probe) (q92 : NSA.Obj.El
                                                                                             (Arr q91.obj q87.obj)) (q93 : NSA.Obj.El q91.obj → Obj.Sub q84) (q94 : Plot q93) => have q95 := (@legal_auto _ _ _
                                                                                             (@Obj.instAllLegal G κ C) q84 q91 :); have q96 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q83 q91 :); have q97 := (Plot.app (Plot.app
                                                                                             (@Hom.legal_image G κ C q91) q96) q95 :); have q98 := (@legal_auto _ _ _ (@Hom.instAllLegal G κ C q83 q84) q85 q91 :); have q99 := (Plot.app
                                                                                             (@legal_ieval_const q91.obj q87.obj q92 q91) (plot_id q91) :); have q100 := (Plot.app (Plot.app q97 q98) (Plot.app (Plot.asLegal q90 q91) q99) :);
                                                                                             have q101 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q91) q95) q100 :); (Plot.app q101 q94 :) :); (@plot_fun q87 (fun i => Obj.Sub q84)
                                                                                             (fun i x => Scale.R G) q6 q51 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => Sub.leak
                                                                                             (Hom.image q85 (q89 i)) y) q102 :) :); (@plot_fun q86 (fun i => Obj.Sub q83) (fun i x => Obj.Sub q84 → Scale.R G) q6 q54 (fun i =>
                                                                                                                                       Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x y => Sub.leak (Hom.image q85 x) y) q104 :)
                                                                                           let q113 := Space.hom (space C) (Space.hom q6 (Space.hom (space C) Piece.space))
                                                                                           exact fun (q1 : Probe) => have q115 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                             have q112 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → HX.Obj C) (q11 : Plot q10) => have q110 := (fun
                                                                                             (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q8.obj)) (q14 : (j : NSA.Obj.El q12.obj) → Flag (q4 (ieval q9 (ieval q13 j)))) (q15 : Plot q14) =>
                                                                                             have q108 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj)) (q18 : (j : NSA.Obj.El q16.obj) → Hom (q4 (ieval q9 (ieval q13
                                                                                             (ieval q17 j)))) (q10 (ieval q13 (ieval q17 j)))) (q19 : Plot q18) => have q82 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q16.obj))
                                                                                             (q22 : (j : NSA.Obj.El q20.obj) → Flag (q10 (ieval q13 (ieval q17 (ieval q21 j))))) (q23 : Plot q22) => have q24 := (Plot.app
                                                                                             (@legal_ieval_const q20.obj q16.obj q21 q20) (plot_id q20) :); have q25 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q20) q24 :);
                                                                                             have q26 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q20) q25 :); have q27 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q20) q26 :);
                                                                                             have q28 := (Plot.app (@legal_crossDensity G κ C κ C q20) (Plot.app (Plot.asLegal q5 q20) q27) :); have q29 := (Plot.app q28 (Plot.app
                                                                                             (Plot.asLegal q11 q20) q26) :); have q30 := (Plot.app q29 (Plot.app (Plot.asLegal q15 q20) q25) :); have q53 := (fun (q31 : Probe)
                                                                                             (q32 : NSA.Obj.El (Arr q31.obj q20.obj)) (q33 : (j : NSA.Obj.El q31.obj) → Obj.Sub (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21
                                                                                             (ieval q32 j))))))) (q34 : Plot q33) => have q50 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q31.obj))
                                                                                             (q37 : (j : NSA.Obj.El q35.obj) → Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q32 (ieval q36 j))))))) (q38 : Plot q37) =>
                                                                                             have q39 := (Plot.app (@legal_ieval_const q35.obj q31.obj q36 q35) (plot_id q35) :); have q40 := (Plot.app
                                                                                             (@legal_ieval_const q31.obj q20.obj q32 q35) q39 :); have q41 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q35) q40 :);
                                                                                             have q42 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q35) q41 :); have q43 := (Plot.app
                                                                                             (@legal_ieval_const q12.obj q8.obj q13 q35) q42 :); have q44 := (Plot.app (@Sub.legal_leak G κ C q35) (Plot.app (Plot.asLegal q11 q35) q43) :);
                                                                                             have q45 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q35) q43 :); have q46 := (Plot.app (@Hom.legal_image G κ C q35) (Plot.app
                                                                                             (Plot.asLegal q5 q35) q45) :); have q47 := (Plot.app q46 (Plot.app (Plot.asLegal q11 q35) q43) :); have q48 := (Plot.app q47 (Plot.app
                                                                                             (Plot.asLegal q19 q35) q41) :); have q49 := (Plot.app q48 (Plot.app (Plot.asLegal q34 q35) q39) :); (Plot.app (Plot.app q44 q49) q38 :) :);
                                                                                             (@plot_fun q31 (fun i => Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q32 i)))))) (fun i x => Scale.R G) q6 q51 (fun i =>
                                                                                             Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => Sub.leak (Hom.image (q18 (ieval q21 (ieval q32 i)))
                                                                                             (q33 i)) y) q50 :) :); have q55 := (@plot_fun q20 (fun i => Obj.Sub (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i)))))) (fun i x => Obj.Sub (q10
                                                                                             (ieval q13 (ieval q17 (ieval q21 i)))) → Scale.R G) q6 q54 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x y => Sub.leak
                                                                                             (Hom.image (q18 (ieval q21 i)) x) y) q53 :); have q80 : (∀ (q56 : NSA.Obj.El q20.obj) (q57 : Probe), Plot fun (i : NSA.Obj.El q57.obj) (x : Obj.Sub
                                                                                                                                            (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 q56)))))) (y : Obj.Sub (q10 (ieval q13 (ieval q17
                                                                                                                                            (ieval q21 q56))))) => Sub.leak (Hom.image (q18 (ieval q21 q56)) x) y) := (fun
                                                                                             (q56 : NSA.Obj.El q20.obj) => let q61 := (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 q56)))) :); let q66 := (q10 (ieval q13 (ieval q17
                                                                                             (ieval q21 q56))) :); (fun (q57 : Probe) => have q77 := (fun (q58 : Probe) (q59 : NSA.Obj.El (Arr q58.obj q57.obj))
                                                                                             (q60 : NSA.Obj.El q58.obj → Obj.Sub q61) (q62 : Plot q60) => have q75 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q58.obj))
                                                                                             (q65 : NSA.Obj.El q63.obj → Obj.Sub q66) (q67 : Plot q65) => have q68 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q66 q63 :);
                                                                                             have q69 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q61 q63 :); have q70 := (Plot.app (Plot.app (@Hom.legal_image G κ C q63) q69) q68 :);
                                                                                             have q71 := (@legal_auto _ _ _ (@Hom.instAllLegal G κ C q61 q66) (q18 (ieval q21 q56)) q63 :); have q72 := (Plot.app
                                                                                             (@legal_ieval_const q63.obj q58.obj q64 q63) (plot_id q63) :); have q73 := (Plot.app (Plot.app q70 q71) (Plot.app (Plot.asLegal q62 q63) q72) :);
                                                                                             have q74 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q63) q68) q73 :); (Plot.app q74 q67 :) :); (@plot_fun q58 (fun i => Obj.Sub q66) (fun i x =>
                                                                                             Scale.R G) q6 q51 (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i y => Sub.leak (Hom.image (q18
                                                                                             (ieval q21 q56)) (q60 i)) y) q75 :) :); (@plot_fun q57 (fun i => Obj.Sub q61) (fun i x => Obj.Sub q66 → Scale.R G) q6 q54 (fun i =>
                                                                                             Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i x y => Sub.leak (Hom.image (q18 (ieval q21 q56)) x) y) q77 :) :) :);
                                                                                             (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q30 q23) q55) q80 (@plot_proof q20 _ q80) :) :); (@plot_fun q16 (fun i => Flag (q10 (ieval q13
                                                                                             (ieval q17 i)))) (fun i x => Piece G) (space C) Piece.space (fun i => instLawSpace) (fun i x => Piece.instLawSpace) (fun i Y => crossDensity (q14
                                                                                             (ieval q17 i)) Y (fun x y => Sub.leak (Hom.image (q18 i) x) y) (q106 (q18 i))) q82 :) :); (@plot_fun q12 (fun i => Hom (q4 (ieval q9
                                                                                             (ieval q13 i))) (q10 (ieval q13 i))) (fun i x => Flag (q10 (ieval q13 i)) → Piece G) q6 (Space.hom (space C) Piece.space) (fun i =>
                                                                                             Hom.instLawZoneSpace) (fun i x => instLawForallHom) (fun i f Y => crossDensity (q14 i) Y (fun x y => Sub.leak (Hom.image f x) y)
                                                                                             (q106 f)) q108 :) :); (@plot_fun q8 (fun i => Flag (q4 (ieval q9 i))) (fun i x => Hom (q4 (ieval q9 i)) (q10 i) → Flag (q10 i) → Piece G) (space C)
                                                                                             (Space.hom q6 (Space.hom (space C) Piece.space)) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X f Y => crossDensity X Y (fun x y =>
                                                                                             Sub.leak (Hom.image f x) y) (q106 f)) q110 :) :); (@plot_fun q2 (fun i => HX.Obj C) (fun i x => Flag (q4 i) → Hom
                                                                                             (q4 i) x → Flag x → Piece G) q7 q113 (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {W} X f Y =>
                                                                                             crossDensity X Y (fun x y => Sub.leak (Hom.image f x) y) (q106 f)) q112 :) :);
                                                                                             (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {W : HX.Obj C} → Flag x → Hom x W → Flag W → Piece G) q7 (Space.hom q7 q113) (fun i =>
                                                                                                instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V W} X f Y => crossDensity X Y (fun x y => Sub.leak
                                                                                                (Hom.image f x) y) (q106 f)) q115 :))

theorem leakDensity_val (f : V ⟶ₕ W) (Z : W.Flag) (t) :
    X.leakDensity f Z t = (f.image (X.cut t)).leak (Z.cut t) := by
  rw [leakDensity,crossDensity_val,cut_zero,cut_zero]
  split <;> simp

theorem leak_layer (f : V ⟶ₕ W) (Z : W.Flag) :
    X.leak f Z = (X.leakDensity f Z).integral := cross_layer ..

@[simp] theorem tr_zero : (0 : V.Flag).tr = 0 := lift_zero _

@[simp] theorem tr_const (a ma) : (V.const a ma).tr = G.res a * V.dim := by
  rw [tr,lift_const (lh := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto V I)) ..]; simp

theorem tr_sort : (X ⊓ Y).tr + (X ⊔ Y).tr = X.tr + Y.tr := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((X ⊓ Y).cut t)) (@Sub.dim G κ C V (cut 0 t))) (@HSub.hSub
     (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((X ⊔ Y).cut t)) (@Sub.dim G κ C V (cut 0 t)))) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut t)) (@Sub.dim G κ C V
     (cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut t)) (@Sub.dim G κ C V (cut 0 t)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : Probe) => Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1)
      have q4 := @congrArg _ (Scale.R G → Scale.R G) (tr (X ⊓ Y)) _ HAdd.hAdd (lift_layer (X ⊓ Y) _ q3)
      have q5 := @congr _ _ _ _ (tr (X ⊔ Y)) _ q4 (lift_layer (X ⊔ Y) _ q3)
      have q6 := @Piece.integral_add G (density (X ⊓ Y) Sub.dim q3) (density (X ⊔ Y) Sub.dim q3)
      have q7 := @congrArg _ (Scale.R G → Prop) _ _ Eq (Eq.trans q5 (Eq.symm q6))
      have q8 := @Piece.integral_add G (density X Sub.dim q3) (density Y Sub.dim q3)
      have q9 := @congrArg _ (Scale.R G → Scale.R G) (tr X) _ HAdd.hAdd (lift_layer X _ q3)
      have q10 := Eq.trans (@congr _ _ _ _ (tr Y) _ q9 (lift_layer Y _ q3)) (Eq.symm q8)
      have q13 := fun (q11 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q11 ((density (X ⊓ Y) Sub.dim q3 + density (X ⊔ Y) Sub.dim q3).val q11) ((density X Sub.dim q3 + density Y Sub.dim q3).val q11)) (q0 q11)
      exact Eq.mpr (id (congr q7 q10)) (Piece.Layer.both q13)); intro t); rw [cut_inf,cut_sup]; linarith [Sub.dim_inf_add_sup (X.cut t) (Y.cut t)]

theorem over_eq : X.over Y = (X ⊔ Y).tr - Y.tr := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (Sub.leak (X.cut t) (Y.cut t)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((X ⊔ Y).cut t)) (@Sub.dim G κ C V
     (cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut t)) (@Sub.dim G κ C V (cut 0 t)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@over_layer G κ C V X Y)
      have q4 := fun (q2 : Probe) => Plot.app (@Sub.legal_dim G κ C q2) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2)
      have q5 := @congrArg _ (Scale.R G → Scale.R G) (tr (X ⊔ Y)) _ HSub.hSub (lift_layer (X ⊔ Y) _ q4)
      have q6 := @Piece.integral_sub G (density (X ⊔ Y) Sub.dim q4) (density Y Sub.dim q4)
      have q7 := Eq.trans (@congr _ _ _ _ (tr Y) _ q5 (lift_layer Y _ q4)) (Eq.symm q6)
      have q12 := fun (q8 : NSA.Obj.El (fixed ℝ)) => have q9 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@overDensity_val G κ C V X Y q8) :); have q10 := (@Piece.sub_val G (density (X ⊔ Y) Sub.dim q4) (density Y Sub.dim q4) q8 :);
        have q11 := (@congr _ _ _ _ _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((X ⊔ Y).cut q8)) (@Sub.dim G κ C V (cut 0 q8))) (@HSub.hSub (Scale.R G) (Scale.R G)
        (Scale.R G) _ (Sub.dim (Y.cut q8)) (@Sub.dim G κ C V (cut 0 q8)))) q9 q10 :); (Eq.mpr (id q11) (q0 q8) :)
      have q13 := @Piece.Layer.both G (overDensity X Y) (density (X ⊔ Y) Sub.dim q4 - density Y Sub.dim q4) Eq Piece.Layer.instRuleEqR q12
      exact Eq.mpr (id (congr q1 q7)) q13); intro t); rw [cut_sup, Sub.leak_eq]; ring

theorem over_eq' : X.over Y = X.tr - (X ⊓ Y).tr := by
  rw [over_eq]; linarith [X.tr_sort Y]

theorem over_nonneg : 0 ≤ X.over Y := by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), 0 ≤ Sub.leak (X.cut t) (Y.cut t) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q1 := @congrArg _ Prop _ _ (LE.le 0) (@over_layer G κ C V X Y)
                                             have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ Prop _ _ (LE.le 0) (@overDensity_val G κ C V X Y q2) :); (Eq.mpr (id q3) (q0 q2) :)
                                             have q5 := @Piece.Layer.right G (overDensity X Y) LE.le Piece.Layer.instRuleLeR q4
                                             exact Eq.mpr (id q1) q5); intro t); exact Sub.leak_nonneg ..
theorem over_triangle (Z : V.Flag) : X.over Z ≤ X.over Y + Y.over Z :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (X.cut t) (Z.cut t) ≤ Sub.leak (X.cut t) (Y.cut t) + Sub.leak (Y.cut t) (Z.cut t) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@over_layer G κ C V X Z)
         have q2 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@over_layer G κ C V X Y)
         have q3 := @Piece.integral_add G (overDensity X Y) (overDensity Y Z)
         have q4 := Eq.trans (congr q2 (@over_layer G κ C V Y Z)) (Eq.symm q3)
         have q9 := fun (q5 : NSA.Obj.El (fixed ℝ)) => have q6 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (@overDensity_val G κ C V X Z q5) :); have q7 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd
           (@overDensity_val G κ C V X Y q5) :); have q8 := (congr q6 (congr q7 (@overDensity_val G κ C V Y Z q5)) :); (Eq.mpr (id q8) (q0 q5) :)
         have q10 := @Piece.Layer.both G (overDensity X Z) (overDensity X Y + overDensity Y Z) LE.le Piece.Layer.instRuleLeR q9
         exact Eq.mpr (id (congr q1 q4)) q10); intro t); exact Sub.leak_triangle ..
@[simp] theorem over_self : X.over X = 0 := by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (X.cut t) (X.cut t) = 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@over_layer G κ C V X X)
                                                   have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@overDensity_val G κ C V X X q2) :); (Eq.mpr (id (congrFun' q3 0)) (q0 q2) :)
                                                   have q5 := @Piece.Layer.left G (overDensity X X) Eq Piece.Layer.instRuleEqR q4
                                                   exact Eq.mpr (id (congrFun' q1 0)) q5); intro t); simp

theorem d₁_nonneg : 0 ≤ X.d₁ Y := add_nonneg (over_nonneg ..) (over_nonneg ..)
theorem d₁_comm : X.d₁ Y = Y.d₁ X := add_comm ..
@[simp] theorem d₁_self : X.d₁ X = 0 := by simp [d₁]
theorem d₁_triangle (Z : V.Flag) : X.d₁ Z ≤ X.d₁ Y + Y.d₁ Z := by
  unfold d₁; linarith [X.over_triangle Y Z, Z.over_triangle Y X]
theorem over_le_d₁ : X.over Y ≤ X.d₁ Y := le_add_of_nonneg_right (over_nonneg ..)
theorem tr_sub_le_over : X.tr - Y.tr ≤ X.over Y := by
  rw [over_eq]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @LE.le (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut t)) (@Sub.dim G κ C V (cut 0 t))) (@HSub.hSub
     (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut t)) (@Sub.dim G κ C V (cut 0 t)))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((X ⊔ Y).cut t)) (@Sub.dim G κ C V
     (cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut t)) (@Sub.dim G κ C V (cut 0 t)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : Probe) => Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1)
      have q4 := @congrArg _ (Scale.R G → Scale.R G) (tr X) _ HSub.hSub (lift_layer X _ q3)
      have q5 := @Piece.integral_sub G (density X Sub.dim q3) (density Y Sub.dim q3)
      have q6 := Eq.trans (@congr _ _ _ _ (tr Y) _ q4 (lift_layer Y _ q3)) (Eq.symm q5)
      have q7 := @Piece.integral_sub G (density (X ⊔ Y) Sub.dim q3) (density Y Sub.dim q3)
      have q8 := @congrArg _ (Scale.R G → Scale.R G) (tr (X ⊔ Y)) _ HSub.hSub (lift_layer (X ⊔ Y) _ q3)
      have q9 := Eq.trans (@congr _ _ _ _ (tr Y) _ q8 (lift_layer Y _ q3)) (Eq.symm q7)
      have q10 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q6) q9
      have q16 := fun (q11 : NSA.Obj.El (fixed ℝ)) => have q12 := (@Piece.sub_val G (density X Sub.dim q3) (density Y Sub.dim q3) q11 :); have q13 := (@congrArg _ (Scale.R G → Prop) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _
        (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut q11)) (@Sub.dim G κ C V (cut 0 q11))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut q11)) (@Sub.dim G κ C V (cut 0 q11)))) LE.le q12 :);
        have q14 := (@Piece.sub_val G (density (X ⊔ Y) Sub.dim q3) (density Y Sub.dim q3) q11 :); have q15 := (@congr _ _ _ _ _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim
        ((X ⊔ Y).cut q11)) (@Sub.dim G κ C V (cut 0 q11))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut q11)) (@Sub.dim G κ C V (cut 0 q11)))) q13 q14 :); (Eq.mpr (id q15) (q0 q11) :)
      have q17 := @Piece.Layer.both G (density X Sub.dim q3 - density Y Sub.dim q3) (density (X ⊔ Y) Sub.dim q3 - density Y Sub.dim q3) LE.le Piece.Layer.instRuleLeR q16
      exact Eq.mpr (id q10) q17); intro t); rw [cut_sup]
  gcongr; exact Sub.dim_mono le_sup_left

variable {X Y}
theorem tr_mono (h : X ≤ Y) : X.tr ≤ Y.tr :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @LE.le (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (X.cut t)) (@Sub.dim G κ C V (cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut t))
        (@Sub.dim G κ C V (cut 0 t))) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q3 := fun (q1 : Probe) => Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1)
         have q4 := @congrArg _ (Scale.R G → Prop) (tr X) _ LE.le (lift_layer X _ q3)
         have q5 := id (@congr _ _ _ _ (tr Y) _ q4 (lift_layer Y _ q3))
         have q8 := fun (q6 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q6 ((density X Sub.dim q3).val q6) ((density Y Sub.dim q3).val q6)) (q0 q6)
         exact Eq.mpr q5 (Piece.Layer.both q8)); intro t); exact sub_le_sub (Sub.dim_mono (h t)) le_rfl

theorem over_of_le (h : X ≤ Y) : X.over Y = 0 := by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (X.cut t) (Y.cut t) = 0 from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@over_layer G κ C V X Y)
                                                        have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@overDensity_val G κ C V X Y q2) :); (Eq.mpr (id (congrFun' q3 0)) (q0 q2) :)
                                                        have q5 := @Piece.Layer.left G (overDensity X Y) Eq Piece.Layer.instRuleEqR q4
                                                        exact Eq.mpr (id (congrFun' q1 0)) q5); intro t); exact Sub.leak_eq_zero.mpr (h t)

theorem over_mono_left (h : X ≤ Y) (Z) : X.over Z ≤ Y.over Z :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (X.cut t) (Z.cut t) ≤ Sub.leak (Y.cut t) (Z.cut t) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@over_layer G κ C V X Z)
         have q5 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (@overDensity_val G κ C V X Z q2) :); (Eq.mpr (id (congr q3 (@overDensity_val G κ C V Y Z q2))) (q0 q2) :)
         have q6 := @Piece.Layer.both G (overDensity X Z) (overDensity Y Z) LE.le Piece.Layer.instRuleLeR q5
         exact Eq.mpr (id (congr q1 (@over_layer G κ C V Y Z))) q6); intro t); exact Sub.leak_mono_left (h t) _
theorem over_anti_right (Z : V.Flag) (h : X ≤ Y) : Z.over Y ≤ Z.over X :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Z.cut t) (Y.cut t) ≤ Sub.leak (Z.cut t) (X.cut t) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@over_layer G κ C V Z Y)
         have q5 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (@overDensity_val G κ C V Z Y q2) :); (Eq.mpr (id (congr q3 (@overDensity_val G κ C V Z X q2))) (q0 q2) :)
         have q6 := @Piece.Layer.both G (overDensity Z Y) (overDensity Z X) LE.le Piece.Layer.instRuleLeR q5
         exact Eq.mpr (id (congr q1 (@over_layer G κ C V Z X))) q6); intro t); exact Sub.leak_anti_right _ (h t)

theorem d₁_of_le (h : X ≤ Y) : X.d₁ Y = Y.tr - X.tr := by
  rw [d₁,over_of_le h, zero_add, over_eq, sup_eq_left.mpr h]

/-! ## Cut estimates -/

theorem dim_sort (x y z w : V.Sub) :
    (x ⊓ y).dim + (z ⊓ w).dim ≤
      (x ⊓ z ⊓ (y ⊓ w)).dim + ((x ⊔ z) ⊓ (y ⊔ w)).dim := by
  rw [← Sub.dim_inf_add_sup, inf_inf_inf_comm]
  exact add_le_add le_rfl (Sub.dim_mono (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right)))

theorem cut_leak_sort (x y z w : V.Sub) :
    (x ⊓ z).leak (y ⊓ w) + (x ⊔ z).leak (y ⊔ w) ≤ x.leak y + z.leak w := by
  unfold Sub.leak; linarith [dim_sort x y z w, x.dim_inf_add_sup z]

theorem cut_image_leak_sort (f : V ⟶ₕ W) (x z : V.Sub) (y w : W.Sub) :
    (f.image (x ⊓ z)).leak (y ⊓ w) + (f.image (x ⊔ z)).leak (y ⊔ w) ≤
      (f.image x).leak y + (f.image z).leak w := by
  rw [Hom.image_sup]
  exact le_trans (add_le_add (Sub.leak_mono_left
    (le_inf (f.image_mono inf_le_left) (f.image_mono inf_le_right)) _) le_rfl)
    (cut_leak_sort ..)

theorem cut_image_leak_comp (f : V ⟶ₕ W) (g : W ⟶ₕ U)
    (x : V.Sub) (y : W.Sub) (z : U.Sub) :
    ((g.comp f).image x).leak z ≤ (f.image x).leak y + (g.image y).leak z := by
  rw [Hom.image_comp]
  exact (Sub.leak_triangle _ (g.image y) _).trans (add_le_add (g.leak_image_le ..) le_rfl)

theorem cut_image_leak_add (f g : V ⟶ₕ W) (x : V.Sub) (y : W.Sub) :
    ((f+g).image x).leak y ≤ (f.image x).leak y + (g.image x).leak y := by
  have h : (f+g).image x ≤ f.image x ⊔ g.image x := Hom.image_le_iff.mpr fun _ p => by
    rw [Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem p,_,g.mem_image_of_mem p,rfl⟩
  exact (Sub.leak_mono_left h y).trans (by simpa using Sub.leak_sup_le (f.image x) (g.image x) y y)

/-! ## Leakage -/

theorem over_sort (X Y Z T : V.Flag) :
    (X ⊓ Z).over (Y ⊓ T) + (X ⊔ Z).over (Y ⊔ T) ≤ X.over Y + Z.over T := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak ((X ⊓ Z).cut t) ((Y ⊓ T).cut t) + Sub.leak ((X ⊔ Z).cut t) ((Y ⊔ T).cut t) ≤ Sub.leak (X.cut t) (Y.cut t) + Sub.leak (Z.cut t) (T.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Piece.integral_add G (overDensity (X ⊓ Z) (Y ⊓ T)) (overDensity (X ⊔ Z) (Y ⊔ T))
      have q2 := Eq.trans (@congr _ _ _ _ _ _ (@congrArg _ _ _ _ _ (@over_layer G κ C V _ _)) (@over_layer G κ C V _ _)) (Eq.symm q1)
      have q3 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@over_layer G κ C V X Y)
      have q4 := @Piece.integral_add G (overDensity X Y) (overDensity Z T)
      have q5 := Eq.trans (congr q3 (@over_layer G κ C V Z T)) (Eq.symm q4)
      have q6 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q2) q5
      have q12 := fun (q7 : NSA.Obj.El (fixed ℝ)) => have q8 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@overDensity_val G κ C V (X ⊓ Z) (Y ⊓ T) q7) :); have q9 := (congr q8 (@overDensity_val G κ C V (X ⊔ Z) (Y ⊔ T) q7) :);
        have q10 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@overDensity_val G κ C V X Y q7) :); have q11 := (congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q9) (congr q10 (@overDensity_val G κ C V Z T q7)) :);
        (Eq.mpr (id q11) (q0 q7) :)
      have q13 := @Piece.Layer.both G (overDensity (X ⊓ Z) (Y ⊓ T) + overDensity (X ⊔ Z) (Y ⊔ T)) (overDensity X Y + overDensity Z T) LE.le Piece.Layer.instRuleLeR q12
      exact Eq.mpr (id q6) q13); intro t); exact cut_leak_sort ..

theorem leak_sort (f : V ⟶ₕ W) (X Z : V.Flag) (Y T : W.Flag) :
    (X ⊓ Z).leak f (Y ⊓ T) + (X ⊔ Z).leak f (Y ⊔ T) ≤ X.leak f Y + Z.leak f T := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f ((X ⊓ Z).cut t)) ((Y ⊓ T).cut t) + Sub.leak (Hom.image f ((X ⊔ Z).cut t)) ((Y ⊔ T).cut t) ≤ Sub.leak (Hom.image f (X.cut t)) (Y.cut t) + Sub.leak (Hom.image f (Z.cut t))
     (T.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Piece.integral_add G (leakDensity (X ⊓ Z) f (Y ⊓ T)) (leakDensity (X ⊔ Z) f (Y ⊔ T))
      have q2 := Eq.trans (@congr _ _ _ _ _ _ (@congrArg _ _ _ _ _ (@leak_layer G κ C V W _ f _)) (@leak_layer G κ C V W _ f _)) (Eq.symm q1)
      have q3 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@leak_layer G κ C V W X f Y)
      have q4 := @Piece.integral_add G (leakDensity X f Y) (leakDensity Z f T)
      have q5 := Eq.trans (congr q3 (@leak_layer G κ C V W Z f T)) (Eq.symm q4)
      have q6 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q2) q5
      have q12 := fun (q7 : NSA.Obj.El (fixed ℝ)) => have q8 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@leakDensity_val G κ C V W (X ⊓ Z) f (Y ⊓ T) q7) :); have q9 := (congr q8 (@leakDensity_val G κ C V W (X ⊔ Z) f
        (Y ⊔ T) q7) :); have q10 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@leakDensity_val G κ C V W X f Y q7) :); have q11 := (congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q9) (congr q10
        (@leakDensity_val G κ C V W Z f T q7)) :); (Eq.mpr (id q11) (q0 q7) :)
      have q13 := @Piece.Layer.both G (leakDensity (X ⊓ Z) f (Y ⊓ T) + leakDensity (X ⊔ Z) f (Y ⊔ T)) (leakDensity X f Y + leakDensity Z f T) LE.le Piece.Layer.instRuleLeR q12
      exact Eq.mpr (id q6) q13); intro t); exact cut_image_leak_sort ..

@[simp] theorem leak_id : X.leak (Hom.id V) Y = X.over Y := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image (Hom.id V) (X.cut t)) (Y.cut t) = Sub.leak (X.cut t) (Y.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@leak_layer G κ C V V X (Hom.id V) Y)
      have q5 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@leakDensity_val G κ C V V X (Hom.id V) Y q2) :); (Eq.mpr (id (congr q3 (@overDensity_val G κ C V X Y q2))) (q0 q2) :)
      have q6 := @Piece.Layer.both G (leakDensity X (Hom.id V) Y) (overDensity X Y) Eq Piece.Layer.instRuleEqR q5
      exact Eq.mpr (id (congr q1 (@over_layer G κ C V X Y))) q6); intro t)
  have e : (Hom.id V).image (X.cut t) = X.cut t := by ext; simp [Hom.mem_image]
  rw [e]

variable (X) (f : V ⟶ₕ W) (Z : W.Flag)

theorem leak_nonneg : 0 ≤ X.leak f Z := by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), 0 ≤ Sub.leak (Hom.image f (X.cut t)) (Z.cut t) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q1 := @congrArg _ Prop _ _ (LE.le 0) (@leak_layer G κ C V W X f Z)
                                               have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ Prop _ _ (LE.le 0) (@leakDensity_val G κ C V W X f Z q2) :); (Eq.mpr (id q3) (q0 q2) :)
                                               have q5 := @Piece.Layer.right G (leakDensity X f Z) LE.le Piece.Layer.instRuleLeR q4
                                               exact Eq.mpr (id q1) q5); intro t); exact Sub.leak_nonneg ..

@[simp] theorem leak_zero : X.leak 0 Z = 0 := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image 0 (X.cut t)) (Z.cut t) = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@leak_layer G κ C V W X 0 Z)
      have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@leakDensity_val G κ C V W X 0 Z q2) :); (Eq.mpr (id (congrFun' q3 0)) (q0 q2) :)
      have q5 := @Piece.Layer.left G (leakDensity X 0 Z) Eq Piece.Layer.instRuleEqR q4
      exact Eq.mpr (id (congrFun' q1 0)) q5); intro t)
  rw [Sub.leak_eq_zero,Hom.image_le_iff]
  simp

@[simp] theorem leak_neg : X.leak (-f) Z = X.leak f Z := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image (-f) (X.cut t)) (Z.cut t) = Sub.leak (Hom.image f (X.cut t)) (Z.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@leak_layer G κ C V W X (-f) Z)
      have q5 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@leakDensity_val G κ C V W X (-f) Z q2) :); have q4 := (id (congr q3 (@leakDensity_val G κ C V W X f Z q2)) :); (Eq.mpr q4 (q0 q2) :)
      have q6 := @Piece.Layer.both G (leakDensity X (-f) Z) (leakDensity X f Z) Eq Piece.Layer.instRuleEqR q5
      exact Eq.mpr (id (congr q1 (@leak_layer G κ C V W X f Z))) q6); intro t)
  have e : (-f).preimage (Z.cut t) = f.preimage (Z.cut t) := by ext; simp
  rw [Hom.leak_image, Hom.leak_image, e]

theorem leak_add (g : V ⟶ₕ W) : X.leak (f+g) Z ≤ X.leak f Z + X.leak g Z :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image (f + g) (X.cut t)) (Z.cut t) ≤ Sub.leak (Hom.image f (X.cut t)) (Z.cut t) + Sub.leak (Hom.image g (X.cut t)) (Z.cut t) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@leak_layer G κ C V W X (f + g) Z)
         have q2 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@leak_layer G κ C V W X f Z)
         have q3 := @Piece.integral_add G (leakDensity X f Z) (leakDensity X g Z)
         have q4 := Eq.trans (congr q2 (@leak_layer G κ C V W X g Z)) (Eq.symm q3)
         have q9 := fun (q5 : NSA.Obj.El (fixed ℝ)) => have q6 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (@leakDensity_val G κ C V W X (f + g) Z q5) :); have q7 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd
           (@leakDensity_val G κ C V W X f Z q5) :); have q8 := (congr q6 (congr q7 (@leakDensity_val G κ C V W X g Z q5)) :); (Eq.mpr (id q8) (q0 q5) :)
         have q10 := @Piece.Layer.both G (leakDensity X (f + g) Z) (leakDensity X f Z + leakDensity X g Z) LE.le Piece.Layer.instRuleLeR q9
         exact Eq.mpr (id (congr q1 q4)) q10); intro t); exact cut_image_leak_add ..

theorem leak_comp (g : W ⟶ₕ U) (T : U.Flag) : X.leak (g.comp f) T ≤ X.leak f Z + Z.leak g T :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image (Hom.comp g f) (X.cut t)) (T.cut t) ≤ Sub.leak (Hom.image f (X.cut t)) (Z.cut t) + Sub.leak (Hom.image g (Z.cut t)) (T.cut t) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@leak_layer G κ C V U X (Hom.comp g f) T)
         have q2 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@leak_layer G κ C V W X f Z)
         have q3 := @Piece.integral_add G (leakDensity X f Z) (leakDensity Z g T)
         have q4 := Eq.trans (congr q2 (@leak_layer G κ C W U Z g T)) (Eq.symm q3)
         have q9 := fun (q5 : NSA.Obj.El (fixed ℝ)) => have q6 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (@leakDensity_val G κ C V U X (Hom.comp g f) T q5) :); have q7 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd
           (@leakDensity_val G κ C V W X f Z q5) :); have q8 := (congr q6 (congr q7 (@leakDensity_val G κ C W U Z g T q5)) :); (Eq.mpr (id q8) (q0 q5) :)
         have q10 := @Piece.Layer.both G (leakDensity X (Hom.comp g f) T) (leakDensity X f Z + leakDensity Z g T) LE.le Piece.Layer.instRuleLeR q9
         exact Eq.mpr (id (congr q1 q4)) q10); intro t); exact cut_image_leak_comp ..

theorem leak_triangle (Y : V.Flag) (T : W.Flag) : X.leak f Z ≤ X.over Y + Y.leak f T + T.over Z :=
  by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f (X.cut t)) (Z.cut t) ≤ Sub.leak (X.cut t) (Y.cut t) + Sub.leak (Hom.image f (Y.cut t)) (T.cut t) + Sub.leak (T.cut t) (Z.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@leak_layer G κ C V W X f Z)
      have q2 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@over_layer G κ C V X Y)
      have q3 := @Piece.integral_add G (overDensity X Y) (leakDensity Y f T)
      have q4 := Eq.trans (congr q2 (@leak_layer G κ C V W Y f T)) (Eq.symm q3)
      have q5 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd q4
      have q6 := @Piece.integral_add G (overDensity X Y + leakDensity Y f T) (overDensity T Z)
      have q7 := Eq.trans (congr q5 (@over_layer G κ C W T Z)) (Eq.symm q6)
      have q13 := fun (q8 : NSA.Obj.El (fixed ℝ)) => have q9 := (@congrArg _ (Scale.R G → Prop) _ _ LE.le (@leakDensity_val G κ C V W X f Z q8) :); have q10 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd
        (@overDensity_val G κ C V X Y q8) :); have q11 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (congr q10 (@leakDensity_val G κ C V W Y f T q8)) :); have q12 := (congr q9 (congr q11 (@overDensity_val G κ C W T Z q8)) :);
        (Eq.mpr (id q12) (q0 q8) :)
      have q14 := @Piece.Layer.both G (leakDensity X f Z) (overDensity X Y + leakDensity Y f T + overDensity T Z) LE.le Piece.Layer.instRuleLeR q13
      exact Eq.mpr (id (congr q1 q7)) q14); intro t)
  refine (Sub.leak_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  exact (Sub.leak_triangle _ _ _).trans (add_le_add (f.leak_image_le ..) le_rfl)

theorem leak_eq_zero (h : ∀ t, f.image (X.cut t) ≤ Z.cut t) : X.leak f Z = 0 :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f (X.cut t)) (Z.cut t) = 0 from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@leak_layer G κ C V W X f Z)
         have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@leakDensity_val G κ C V W X f Z q2) :); (Eq.mpr (id (congrFun' q3 0)) (q0 q2) :)
         have q5 := @Piece.Layer.left G (leakDensity X f Z) Eq Piece.Layer.instRuleEqR q4
         exact Eq.mpr (id (congrFun' q1 0)) q5); intro t); exact Sub.leak_eq_zero.mpr (h t)

variable {X Z} {a b : ℝˢ}

theorem Within.leak_le_rank (hx : X.Within a b) (hz : Z.Within a b)
    (ma : G.Mod a) (mb : G.Mod b) :
    X.leak f Z ≤ max (G.res b - G.res a) 0 * f.rank := by
  rw [← Piece.integral_pulse _ _ ma mb]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f (X.cut t)) (Z.cut t) ≤ if a < t ∧ t ≤ b then Hom.rank f else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (@leak_layer G κ C V W X f Z)
      have q2 := congrFun' q1 (Piece.integral (Piece.pulse a b ma mb (Hom.rank f)))
      have q5 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@id (Piece.Layer.Rule.Goal LE.le q3 ((leakDensity X f Z).val q3) ((Piece.pulse a b ma mb (Hom.rank f)).val q3) = (Sub.leak (Hom.image f (X.cut q3))
        (Z.cut q3) ≤ if a < q3 ∧ q3 ≤ b then Hom.rank f else 0)) (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ LE.le (@leakDensity_val G κ C V W X f Z q3)) _) :); (Eq.mpr q4 (q0 q3) :)
      exact Eq.mpr (id q2) (Piece.Layer.both q5)); intro t)
  split
  · exact (Sub.leak_le_dim ..).trans (Sub.dim_mono (f.image_le_range _))
  · next h =>
      rcases le_or_gt t a with e|e
      · simp [hz.low e]
      · simp [hx.high (not_le.mp (mt (And.intro e) h))]

theorem Within.over_le_dim (hx : X.Within a b) (hy : Y.Within a b)
    (ma : G.Mod a) (mb : G.Mod b) :
    X.over Y ≤ max (G.res b - G.res a) 0 * V.dim :=
  calc
    _ = X.leak (Hom.id _) Y := leak_id.symm
    _ ≤ _ := (hx.leak_le_rank _ hy ma mb).trans (mul_le_mul_of_nonneg_left
      ((Hom.id _).rank_le_left) (le_max_right ..))

/-- Lift is Lipschitz in d₁ given bounded slopes. -/
theorem lift_sub_le (X Y : V.Flag) (h : V.Sub → G.R) (k : G.R)
    (slope : ∀ x y, x ≤ y → |h y - h x| ≤ k * (y.dim - x.dim))
    (l : Legal h) :
    X.lift h - Y.lift h ≤ k * X.d₁ Y := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h (X.cut t) - h (cut 0 t) - (h (Y.cut t) - h (cut 0 t)) ≤ k * (Sub.leak (X.cut t) (Y.cut t) + Sub.leak (Y.cut t) (X.cut t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (lift_layer X _ (fun (q1 : Probe) => l q1))
      have q3 := congr q2 (lift_layer Y _ (fun (q1 : Probe) => l q1))
      have q5 := fun (q4 : Probe) => l q4
      have q6 := @Piece.integral_sub G (density X h q5) (density Y h q5)
      have q7 := @congrArg _ (Scale.R G → Prop) _ _ LE.le (Eq.trans q3 (Eq.symm q6))
      have q8 := @congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@over_layer G κ C V X Y)
      have q9 := @Piece.integral_add G (overDensity X Y) (overDensity Y X)
      have q10 := Eq.trans (congr q8 (@over_layer G κ C V Y X)) (Eq.symm q9)
      have q11 := @congrArg _ (Scale.R G) (d₁ X Y) _ (HMul.hMul k) q10
      have q12 := @Piece.integral_smul G (overDensity X Y + overDensity Y X) k
      have q18 := fun (q13 : NSA.Obj.El (fixed ℝ)) => have q14 := (@congrArg _ (Scale.R G → Scale.R G) _ _ HAdd.hAdd (@overDensity_val G κ C V X Y q13) :); have q15 := (@congrArg _ (Scale.R G) _ _ (HMul.hMul k) (congr q14
        (@overDensity_val G κ C V Y X q13)) :); have q16 := (@Piece.sub_val G (density X h q5) (density Y h q5) q13 :); have q17 := (@congrArg _ (Scale.R G → Prop) _ (h (X.cut q13) - h (cut 0 q13) - (h (Y.cut q13) - h
        (cut 0 q13))) LE.le q16 :); (Eq.mpr (id (congr q17 q15)) (q0 q13) :)
      have q19 := @Piece.Layer.both G (density X h q5 - density Y h q5) (k • (overDensity X Y + overDensity Y X)) LE.le Piece.Layer.instRuleLeR q18
      exact Eq.mpr (id (congr q7 (Eq.trans q11 (Eq.symm q12)))) q19); intro t)
  unfold Sub.leak
  rw [inf_comm (Y.cut t)]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := X.cut t
   let q3 := h (cut 0 t)
   let q4 := Y.cut t
   let q5 := Sub.dim (q2 ⊓ q4)
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
   let q8 := h (q2 ⊓ q4)
   let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
   have q10 := @Cash.Proof.cLeaf (Scale.R G) q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q8) q10
   let q12 := Cash.Proof.pre (h q4) 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (h q4)) q11 (@Cash.Proof.ajs (Scale.R G) q7 q13 q14)
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q17 := @Cash.Proof.cLeaf (Scale.R G) q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q20 := @Cash.Proof.both (Scale.R G) _ q14 q13 q18 q19 Cash.Proof.z Cash.Proof.z Cash.Proof.z q16 q17 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q21 := @Cash.Proof.cLeaf (Scale.R G) q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := Cash.Proof.both _ _ _ _ _ _ _ q10 q21 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   let q23 := h q4 - q8
   have q24 := @Cash.Proof.normNeg (Scale.R G) _ (-q23) (Cash.Proof.node q18 q19) (Cash.Proof.node q14 q13) (@Cash.Proof.normNeg _ q7 _ _ _ q15 q20) q22
   let q25 := |q23|
   let q26 := Cash.Proof.pre q25 1 Cash.Proof.eps
   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q28 := @Cash.Proof.aj (Scale.R G) q7 q14 (Cash.Proof.node q27 q13)
   have q29 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q27 q13) q28
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q25) q24 q29
   have q31 := @And.right (0 ≤ |q23|) (q23 ≤ |q23| ∧ -q23 ≤ |q23| ∧ (|q23| = q23 ∨ |q23| = -q23)) (@Cash.Rules.abs_rule (Scale.R G) q7 q23)
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (And.left (And.right q31))
   let q33 := h q2 - q8
   let q34 := |q33|
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (h q2)) q11 (@Cash.Proof.ajs _ _ _ q14)
   let q36 := Cash.Proof.pre (h q2) 1 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf (Scale.R G) q7 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q16 q37 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   let q39 := Cash.Proof.pre q34 1 Cash.Proof.eps
   let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q41 := @Cash.Proof.aj (Scale.R G) q7 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
   have q42 := @Cash.Proof.aj (Scale.R G) q7 q18 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36))
   have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q34) (Cash.Proof.normNeg _ _ _ q35 q38) (Cash.Proof.right1 _ _ _ _ _ q41 q42)
   have q44 := @And.right (0 ≤ |q33|) (q33 ≤ |q33| ∧ -q33 ≤ |q33| ∧ (|q33| = q33 ∨ |q33| = -q33)) (@Cash.Rules.abs_rule (Scale.R G) q7 q33)
   have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (And.left q44)
   let q46 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q47 := @Cash.Proof.cLeaf (Scale.R G) q7 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q3) q47
   have q49 := @Cash.Proof.ajs (Scale.R G) q7 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46)
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (h q4)) q48 q49
   have q51 := @Cash.Proof.cLeaf (Scale.R G) q7 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 q17 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub _ _ _ q3 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (h q2)) (@Cash.Proof.normNeg _ _ q3 _ _ (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
     (@Cash.Proof.ajs _ _ _ _)) (Cash.Proof.normNeg _ _ _ q50 q52) (@Cash.Proof.both _ _ _ _ _ q19 _ _ _ q51 (@Cash.Proof.ajs _ _ _ q19) (@Cash.Proof.azl _ _ _))
   let q54 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q55 := @Cash.Proof.cLeaf (Scale.R G) q7 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q5) q55
   let q57 := Cash.Proof.pre (Sub.dim q2) 1 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q59 := @Cash.Proof.ajs (Scale.R G) q7 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (Sub.dim q2)) q56 q59
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (Sub.dim q4)) q56 (@Cash.Proof.ajs _ _ _ _)
   have q62 := @Cash.Proof.aLeaf (Scale.R G) q7 q54 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q63 := Cash.Proof.leaf ⟨0, 2, 0⟩ q54
   have q64 := Cash.Proof.left0 _ _ _ _ _ q62 (@Cash.Proof.aj (Scale.R G) q7 q63 q58)
   let q65 := Cash.Proof.pre (Sub.dim q4) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q63 q58) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
   have q67 := Cash.Proof.normAdd _ _ _ _ _ q60 q61 (Cash.Proof.right0 _ _ _ _ _ q64 q66)
   have q68 := @Cash.Proof.preL (Scale.R G) _ k Cash.Proof.eps q54 q54 1 (@Cash.Proof.epsL (Scale.R G) q7 q54)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q68 (@Eq.refl Bool true)
   have q70 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q57)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   let q72 := Cash.Proof.pre k 1 q54
   let q73 := Cash.Proof.leaf ⟨0, 2, 0⟩ q72
   let q74 := Cash.Proof.pre k 1 q57
   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
   have q76 := Cash.Proof.mulR _ _ _ _ _ _ q69 q71 (@Cash.Proof.ajs (Scale.R G) q7 q73 q75)
   have q77 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q7 q65)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   let q79 := Cash.Proof.pre k 1 q65
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q81 := @Cash.Proof.ajs (Scale.R G) q7 (Cash.Proof.node q75 q73) q80
   have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 k) q67 (Cash.Proof.mulR _ _ _ _ _ _ q76 q78 q81)
   have q83 := @Cash.Proof.cLeaf (Scale.R G) q7 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @Cash.Proof.cLeaf (Scale.R G) q7 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.cLeaf (Scale.R G) q7 q72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   let q87 := Cash.Proof.leaf ⟨2, 0, 0⟩ q72
   have q88 := @Cash.Proof.both (Scale.R G) _ q75 q73 q86 q87 Cash.Proof.z Cash.Proof.z Cash.Proof.z q84 q85 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ q83 q88 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   let q90 := Cash.Proof.node q87 q19
   have q91 := @Cash.Proof.aj (Scale.R G) q7 q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
   have q92 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q19 q87) q91
   let q93 := Cash.Proof.node q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
   have q94 := Cash.Proof.right1 _ _ _ _ _ q92 (@Cash.Proof.aj (Scale.R G) q7 q86 q93)
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   have q96 := @Cash.Proof.aj (Scale.R G) q7 q95 (Cash.Proof.node q86 q93)
   have q97 := Cash.Proof.normSub _ _ _ _ _ q53 (Cash.Proof.normNeg _ _ _ q82 q89) (Cash.Proof.right1 _ _ _ _ _ q94 q96)
   have q99 := @Cash.Proof.cLeaf (Scale.R G) q7 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.right1 (Scale.R G) _ q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) Cash.Proof.z q90 q99 (@Cash.Proof.azr (Scale.R G) q7 q90)
   let q101 := Cash.Proof.node q40 q86
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q40 q86) q100 (@Cash.Proof.aj (Scale.R G) q7 q101 q90)
   have q103 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q18 q95) (Cash.Proof.node q101 q90)
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q18 q95) q102 q103
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q68 rfl
   let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   have q107 := Cash.Proof.mulR _ _ _ _ _ _ q105 q71 (@Cash.Proof.ajs (Scale.R G) q7 q106 q75)
   have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 k) q60 q107
   have q109 := @Cash.Proof.cLeaf (Scale.R G) q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q110 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q111 := @Cash.Proof.normNeg (Scale.R G) _ q34 q40 q110 (@Cash.Proof.normAtom (Scale.R G) q7 q34) q109
   have q112 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q110 q75) q106
   have q113 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q75 q110) q112
   have q114 := @inf_le_left (Obj.Sub V) Sub.instLattice.toSemilatticeInf q2 q4
   have q115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q108 q111 q113) (slope _ _ q114)
   have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 k) q61 (@Cash.Proof.mulR _ _ _ _ _ q106 q80 _ q105 q78 (@Cash.Proof.ajs _ _ q106 q80))
   have q117 := @Cash.Proof.cLeaf (Scale.R G) q7 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q118 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q119 := @Cash.Proof.normNeg (Scale.R G) _ q25 q27 q118 (@Cash.Proof.normAtom (Scale.R G) q7 q25) q117
   have q120 := @Cash.Proof.aj (Scale.R G) q7 q80 (Cash.Proof.node q118 q106)
   have q121 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q106 q118) q120
   have q122 := @inf_le_right (Obj.Sub V) Sub.instLattice.toSemilatticeInf q2 q4
   have q123 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q116 q119 q121) (slope _ _ q122)
   have q124 := @Cash.Proof.aLeaf (Scale.R G) q7 q72 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q125 := Cash.Proof.node q75 q118
   have q126 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q7 q75 q118) (@Cash.Proof.aj (Scale.R G) q7 q110 q125)
   let q127 := Cash.Proof.node q110 q125
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q126 q124 (@Cash.Proof.aj (Scale.R G) q7 q127 q73)
   have q129 := @Cash.Proof.aj (Scale.R G) q7 q80 (Cash.Proof.node q127 q73)
   have q130 := Cash.Proof.hadd _ _ _ _ _ q115 q123 (Cash.Proof.right1 _ _ _ _ _ q128 q129)
   have q131 := @Cash.Proof.cLeaf (Scale.R G) q7 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.left1 (Scale.R G) _ q18 q95 q80 Cash.Proof.z q18 q131 (@Cash.Proof.azr (Scale.R G) q7 q18)
   have q133 := @Cash.Proof.cLeaf (Scale.R G) q7 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @Cash.Proof.right0 (Scale.R G) _ q75 q118 q86 Cash.Proof.z q118 q133 (@Cash.Proof.azl (Scale.R G) q7 q118)
   have q135 := @Cash.Proof.both (Scale.R G) _ q40 q86 q110 q125 Cash.Proof.z q118 q118 q109 q134 (@Cash.Proof.azl (Scale.R G) q7 q118)
   have q136 := @Cash.Proof.cLeaf (Scale.R G) q7 q72 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q137 := @Cash.Proof.left0 (Scale.R G) _ q87 q19 q73 Cash.Proof.z q19 q136 (@Cash.Proof.azl (Scale.R G) q7 q19)
   have q138 := @Cash.Proof.both (Scale.R G) _ q101 q90 q127 q73 q118 q19 (Cash.Proof.node q118 q19) q135 q137 (@Cash.Proof.aj (Scale.R G) q7 q118 q19)
   have q139 := @Cash.Proof.aj (Scale.R G) q7 q18 (Cash.Proof.node q118 q19)
   have q142 := fun (q1 : ¬h q2 - q3 - (h q4 - q3) ≤ k * (Sub.dim q2 - q5 + (Sub.dim q4 - Sub.dim (q2 ⊓ q4)))) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q97 (@Cash.Proof.negLE _ _ _ _ q1) :);
     have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q45 q98 q104) q130 (Cash.Proof.both _ _ _ _ _ _ _ q132 q138 q139) :);
     have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q32 q140 (@Cash.Proof.both _ _ q14 _ q18 _ _ _ _ q16 (@Cash.Proof.both _ _ q27 q13 q118 q19 _ _ _ q117 q17 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)) (@Cash.Proof.azl
     (Scale.R G) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q141 :)
   exact Classical.byContradiction q142)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
