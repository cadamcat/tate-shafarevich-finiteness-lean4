-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Move
public import OAI.NumberTheory.RankCircuits.Flags.Score

/-!
# Filtered maps and leakage
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj}

/-- f sends cuts of X into corresponding cuts of Y. -/
def Via (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) : Prop :=
  ∀ t, f.image (X.cut t) ≤ Y.cut t

/-- Connect X → Y by growing Y. -/
def feed (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  X.zip (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_sup J_1) (legal_auto W J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1) (legal_auto V J_1))
                   (legal_auto W J_1)) (legal_auto f J_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) a_1) Y (fun a b => f.image a ⊔ b)
    ⟨fun l r => sup_le_sup (f.image_mono l) r,by simp,by simp⟩

set_option maxRecDepth 100000 in
theorem legal_feed : Legal (@feed G κ C) := by unfold feed; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q6 := C.zoneSpace
                                                                      let q7 := Space.prod (internalSpace Dyn) (Space.prod q6 q6)
                                                                      let q54 := Space.hom q6 q6
                                                                      have q125 := fun {q105 : HX.Obj C} {q106 : HX.Obj C} (q107 : Hom q105 q106) =>
                                                                        have q115 := (fun {q108 : Obj.Sub q105} {q109 : Obj.Sub q106} {q110 : Obj.Sub q105} {q111 : Obj.Sub q106} (q112 : q108 ≤ q110) (q113 : q109 ≤ q111) => sup_le_sup
                                                                        (@Hom.image_mono _ _ _ _ q106 q107 _ _ q112) q113 :); have q116 := (@congrArg _ (Obj.Sub q106 → Obj.Sub q106) _ _ max (@Hom.image_bot G κ C q105 q106 q107) :);
                                                                        have q117 := (@instReflLe (Obj.Sub q106) Sub.instPartialOrder.toPreorder :); have q118 := (sup_of_le_left (of_eq_true (eq_true (@Std.le_refl _ _ q117 ⊥))) :);
                                                                        have q119 := (@congrArg _ (Obj.Sub q106 → Prop) _ _ Eq (Eq.trans (congrFun' q116 ⊥) q118) :); have q120 := (Eq.trans (congrFun' q119 ⊥) (@eq_self (Obj.Sub q106) ⊥) :);
                                                                        have q121 := (@le_top (Obj.Sub q106) Sub.instLattice.toLE Sub.instBoundedOrder.toOrderTop (Hom.range q107) :); have q122 := (@congrArg _ (Obj.Sub q106 → Prop)
                                                                        (Hom.image q107 ⊤ ⊔ ⊤) _ Eq (sup_of_le_right (of_eq_true (eq_true q121))) :); have q123 := (Eq.trans (congrFun' q122 ⊤) (@eq_self (Obj.Sub q106) ⊤) :);
                                                                        (ZipOK.mk @q115 (of_eq_true q120) (of_eq_true q123) :)
                                                                      have q149 := fun {q126 : HX.Obj C} {q127 : HX.Obj C} (q128 : Hom q126 q127) (q129 : Probe) => have q147 := (fun (q130 : Probe) (q131 : NSA.Obj.El (Arr q130.obj q129.obj))
                                                                        (q132 : NSA.Obj.El q130.obj → Obj.Sub q126) (q133 : Plot q132) => have q145 := (fun (q134 : Probe) (q135 : NSA.Obj.El (Arr q134.obj q130.obj))
                                                                        (q136 : NSA.Obj.El q134.obj → Obj.Sub q127) (q137 : Plot q136) => have q138 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q127 q134 :);
                                                                        have q139 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q126 q134 :); have q140 := (Plot.app (Plot.app (@Hom.legal_image G κ C q134) q139) q138 :);
                                                                        have q141 := (@legal_auto _ _ _ (@Hom.instAllLegal G κ C q126 q127) q128 q134 :); have q142 := (Plot.app (@legal_ieval_const q134.obj q130.obj q135 q134)
                                                                        (plot_id q134) :); have q143 := (Plot.app (Plot.app q140 q141) (Plot.app (Plot.asLegal q133 q134) q142) :); have q144 := (Plot.app (Plot.app
                                                                        (@Sub.legal_sup G κ C q134) q138) q143 :); (Plot.app q144 q137 :) :); (@plot_fun q130 (fun i => Obj.Sub q127) (fun i x => Obj.Sub q127) q6 q6 (fun i =>
                                                                        Sub.instLawZoneSpace) (fun i x => Sub.instLawZoneSpace) (fun i b => Hom.image q128 (q132 i) ⊔ b) q145 :) :);
                                                                        (@plot_fun q129 (fun i => Obj.Sub q126) (fun i x => Obj.Sub q127 → Obj.Sub q127) q6 q54 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i a b =>
                                                                           Hom.image q128 a ⊔ b) q147 :)
                                                                      let q152 := Space.hom (space C) (space C)
                                                                      let q157 := Space.hom (space C) (Space.hom q6 q152)
                                                                      exact fun (q1 : Probe) => have q159 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q156 := (fun
                                                                        (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → HX.Obj C) (q11 : Plot q10) => have q154 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                        (Arr q12.obj q8.obj)) (q14 : (j : NSA.Obj.El q12.obj) → Flag (q4 (ieval q9 (ieval q13 j)))) (q15 : Plot q14) => have q151 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                        (Arr q16.obj q12.obj)) (q18 : (j : NSA.Obj.El q16.obj) → Hom (q4 (ieval q9 (ieval q13 (ieval q17 j)))) (q10 (ieval q13 (ieval q17 j)))) (q19 : Plot q18) =>
                                                                        have q104 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q16.obj)) (q22 : (j : NSA.Obj.El q20.obj) → Flag (q10 (ieval q13 (ieval q17 (ieval q21 j)))))
                                                                        (q23 : Plot q22) => have q24 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q20) (plot_id q20) :); have q25 := (Plot.app
                                                                        (@legal_ieval_const q16.obj q12.obj q17 q20) q24 :); have q26 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q20) q25 :); have q27 := (Plot.app
                                                                        (@legal_ieval_const q8.obj q2.obj q9 q20) q26 :); have q28 := (Plot.app (@legal_zip G κ C κ C κ C q20) (Plot.app (Plot.asLegal q5 q20) q27) :);
                                                                        have q29 := (Plot.app q28 (Plot.app (Plot.asLegal q11 q20) q26) :); have q30 := (Plot.app q29 (Plot.app (Plot.asLegal q11 q20) q26) :); have q31 := (Plot.app q30
                                                                        (Plot.app (Plot.asLegal q15 q20) q25) :); have q53 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q20.obj)) (q34 : (j : NSA.Obj.El q32.obj) → Obj.Sub (q4
                                                                        (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q33 j))))))) (q35 : Plot q34) => have q51 := (fun (q36 : Probe) (q37 : NSA.Obj.El (Arr q36.obj q32.obj))
                                                                        (q38 : (j : NSA.Obj.El q36.obj) → Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q33 (ieval q37 j))))))) (q39 : Plot q38) => have q40 := (Plot.app
                                                                        (@legal_ieval_const q36.obj q32.obj q37 q36) (plot_id q36) :); have q41 := (Plot.app (@legal_ieval_const q32.obj q20.obj q33 q36) q40 :); have q42 := (Plot.app
                                                                        (@legal_ieval_const q20.obj q16.obj q21 q36) q41 :); have q43 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q36) q42 :); have q44 := (Plot.app
                                                                        (@legal_ieval_const q12.obj q8.obj q13 q36) q43 :); have q45 := (Plot.app (@Sub.legal_sup G κ C q36) (Plot.app (Plot.asLegal q11 q36) q44) :); have q46 := (Plot.app
                                                                        (@legal_ieval_const q8.obj q2.obj q9 q36) q44 :); have q47 := (Plot.app (@Hom.legal_image G κ C q36) (Plot.app (Plot.asLegal q5 q36) q46) :); have q48 := (Plot.app q47
                                                                        (Plot.app (Plot.asLegal q11 q36) q44) :); have q49 := (Plot.app q48 (Plot.app (Plot.asLegal q19 q36) q42) :); have q50 := (Plot.app q49 (Plot.app
                                                                        (Plot.asLegal q35 q36) q40) :); (Plot.app (Plot.app q45 q50) q39 :) :); (@plot_fun q32 (fun i => Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q33 i))))))
                                                                        (fun i x => Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q33 i)))))) q6 q6 (fun i => Sub.instLawZoneSpace) (fun i x => Sub.instLawZoneSpace) (fun i b =>
                                                                        Hom.image (q18 (ieval q21 (ieval q33 i))) (q34 i) ⊔ b) q51 :) :); have q55 := (@plot_fun q20 (fun i => Obj.Sub (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i))))))
                                                                        (fun i x => Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 i)))) → Obj.Sub (q10 (ieval q13 (ieval q17 (ieval q21 i))))) q6 q54 (fun i => Sub.instLawZoneSpace)
                                                                        (fun i x => instLawForallHom) (fun i a b => Hom.image (q18 (ieval q21 i)) a ⊔ b) q53 :);
                                                                        have q76 : (∀ (q56 : NSA.Obj.El q20.obj), ZipOK fun x => max (Hom.image (q18 (ieval q21 q56)) x)) := (fun (q56 : NSA.Obj.El q20.obj) => let q58 := (ieval q13 (ieval q17
                                                                        (ieval q21 q56)) :); let q60 := (q10 q58 :); have q66 := (fun {q57 : Obj.Sub (q4 (ieval q9 q58))} {q59 : Obj.Sub q60} {q61 : Obj.Sub (q4
                                                                        (ieval q9 q58))} {q62 : Obj.Sub q60} (q63 : q57 ≤ q61) (q64 : q59 ≤ q62) => have q65 := (@Hom.image_mono _ _ _ _ q60 (q18 (ieval q21 q56)) _ _ q63 :);
                                                                        (sup_le_sup q65 q64 :) :); have q67 := (@Hom.image_bot G κ C (q4 (ieval q9 q58)) q60 (q18 (ieval q21 q56)) :); have q68 := (@congrArg _
                                                                        (Obj.Sub q60 → Obj.Sub q60) _ _ max q67 :); have q69 := (@instReflLe (Obj.Sub q60) Sub.instPartialOrder.toPreorder :); have q70 := (sup_of_le_left (of_eq_true (eq_true
                                                                        (@Std.le_refl _ _ q69 ⊥))) :); have q71 := (@congrArg _ (Obj.Sub q60 → Prop) _ _ Eq (Eq.trans (congrFun' q68 ⊥) q70) :); have q72 := (Eq.trans (congrFun' q71 ⊥)
                                                                        (@eq_self (Obj.Sub q60) ⊥) :); have q73 := (@le_top (Obj.Sub q60) Sub.instLattice.toLE Sub.instBoundedOrder.toOrderTop (Hom.range (q18 (ieval q21 q56))) :);
                                                                        have q74 := (@congrArg _ (Obj.Sub q60 → Prop) (Hom.image (q18 (ieval q21 q56)) ⊤ ⊔ ⊤) _ Eq (sup_of_le_right (of_eq_true (eq_true q73))) :); have q75 := (Eq.trans
                                                                        (congrFun' q74 ⊤) (@eq_self (Obj.Sub q60) ⊤) :); (ZipOK.mk @q66 (of_eq_true q72) (of_eq_true q75) :) :); have q77 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                        (Plot.app q31 q23) q55) q76 (@plot_proof q20 _ q76) :); have q102 : (∀ (q78 : NSA.Obj.El q20.obj) (q79 : Probe), Plot fun (i : NSA.Obj.El q79.obj) (a : Obj.Sub (q4
                                                                                                                                  (ieval q9 (ieval q13 (ieval q17 (ieval q21 q78)))))) (b : Obj.Sub (q10 (ieval q13 (ieval q17
                                                                                                                                  (ieval q21 q78))))) => Hom.image (q18 (ieval q21 q78)) a ⊔ b) := (fun (q78 : NSA.Obj.El q20.obj) =>
                                                                        let q83 := (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 q78)))) :); let q88 := (q10 (ieval q13 (ieval q17 (ieval q21 q78))) :); (fun (q79 : Probe) => have q99 := (fun
                                                                        (q80 : Probe) (q81 : NSA.Obj.El (Arr q80.obj q79.obj)) (q82 : NSA.Obj.El q80.obj → Obj.Sub q83) (q84 : Plot q82) => have q97 := (fun (q85 : Probe) (q86 : NSA.Obj.El
                                                                        (Arr q85.obj q80.obj)) (q87 : NSA.Obj.El q85.obj → Obj.Sub q88) (q89 : Plot q87) => have q90 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q88 q85 :);
                                                                        have q91 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q83 q85 :); have q92 := (Plot.app (Plot.app (@Hom.legal_image G κ C q85) q91) q90 :);
                                                                        have q93 := (@legal_auto _ _ _ (@Hom.instAllLegal G κ C q83 q88) (q18 (ieval q21 q78)) q85 :); have q94 := (Plot.app (@legal_ieval_const q85.obj q80.obj q86 q85)
                                                                        (plot_id q85) :); have q95 := (Plot.app (Plot.app q92 q93) (Plot.app (Plot.asLegal q84 q85) q94) :); have q96 := (Plot.app (Plot.app
                                                                        (@Sub.legal_sup G κ C q85) q90) q95 :); (Plot.app q96 q89 :) :); (@plot_fun q80 (fun i => Obj.Sub q88) (fun i x => Obj.Sub q88) q6 q6 (fun i => Sub.instLawZoneSpace)
                                                                        (fun i x => Sub.instLawZoneSpace) (fun i b => Hom.image (q18 (ieval q21 q78)) (q82 i) ⊔ b) q97 :) :); (@plot_fun q79 (fun i => Obj.Sub q83) (fun i x =>
                                                                        Obj.Sub q88 → Obj.Sub q88) q6 q54 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun i a b => Hom.image (q18 (ieval q21 q78)) a ⊔ b) q99 :) :) :);
                                                                        (@Plot.app _ _ _ _ _ _ _ _ q77 q102 (@plot_proof q20 _ q102) :) :); (@plot_fun q16 (fun i => Flag (q10 (ieval q13 (ieval q17 i)))) (fun i x => Flag (q10 (ieval q13
                                                                        (ieval q17 i)))) (space C) (space C) (fun i => instLawSpace) (fun i x => instLawSpace) (fun i Y => zip (q14 (ieval q17 i)) Y (fun a b => Hom.image (q18 i) a ⊔ b) (q125
                                                                        (q18 i)) (q149 (q18 i))) q104 :) :); (@plot_fun q12 (fun i => Hom (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i))) (fun i x => Flag (q10 (ieval q13 i)) → Flag (q10
                                                                        (ieval q13 i))) q6 q152 (fun i => Hom.instLawZoneSpace) (fun i x => instLawForallHom) (fun i f Y => zip (q14 i) Y (fun a b => Hom.image f a ⊔ b) (q125 f)
                                                                        (q149 f)) q151 :) :); (@plot_fun q8 (fun i => Flag (q4 (ieval q9 i))) (fun i x => Hom (q4 (ieval q9 i)) (q10 i) → Flag (q10 i) → Flag (q10 i)) (space C)
                                                                        (Space.hom q6 q152) (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X f Y => zip X Y (fun a b => Hom.image f a ⊔ b) (q125 f) (q149 f)) q154 :) :);
                                                                        (@plot_fun q2 (fun i => HX.Obj C) (fun i x => Flag (q4 i) → Hom (q4 i) x → Flag x → Flag x) q7 q157 (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                        instLawForallHom) (fun i {W} X f Y => zip X Y (fun a b => Hom.image f a ⊔ b) (q125 f) (q149 f)) q156 :) :);
                                                                        (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {W : HX.Obj C} → Flag x → Hom x W → Flag W → Flag W) q7 (Space.hom q7 q157) (fun i =>
                                                                           instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V W} X f Y => zip X Y (fun a b => Hom.image f a ⊔ b) (q125 f) (q149 f)) q159 :))

variable {X Z : V.Flag} {f : V ⟶ₕ W} {Y T : W.Flag}

@[simp] theorem cut_feed (t) : (X.feed f Y).cut t = f.image (X.cut t) ⊔ Y.cut t := rfl

theorem feed_le : X.feed f Y ≤ T ↔ X.Via f T ∧ Y ≤ T :=
  ⟨fun h => ⟨fun t => le_sup_left.trans (h t),fun t => le_sup_right.trans (h t)⟩,
    fun h t => sup_le (h.1 t) (h.2 t)⟩

theorem via_iff : X.Via f Y ↔ ∀ t, X.cut t ≤ f.preimage (Y.cut t) :=
  forall_congr' fun _ => Hom.image_le

theorem Via.leak (h : X.Via f Y) : X.leak f Y = 0 := leak_eq_zero _ _ _ h

theorem Via.comp (h : X.Via f Y) {S : U.Flag} {g : W ⟶ₕ U}
    (k : Y.Via g S) : X.Via (g.comp f) S :=
  fun t => by rw [Hom.image_comp]; exact (g.image_mono (h t)).trans (k t)

theorem Via.combine (h : X.Via f Y) (k : Z.Via f T) (p m) :
    (X.combine Z p m).Via f (Y.combine T p m) := by
  rw [via_iff]; intro t
  rw [cut_combine_le]
  intro a b e
  rw [← Hom.image_le]
  exact (le_inf ((f.image_mono inf_le_left).trans (h a))
    ((f.image_mono inf_le_right).trans (k b))).trans (le_cut_combine e)

theorem Via.plus (h : X.Via f Y) (k : Z.Via f T) : (X+Z).Via f (Y+T) := h.combine k _ _

variable (X f Y)

theorem via_feed : X.Via f (X.feed f Y) := (feed_le.mp le_rfl).1
theorem le_feed : Y ≤ X.feed f Y := (feed_le.mp le_rfl).2

theorem leak_tr : X.leak f Y = (X.feed f Y).tr - Y.tr := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (Sub.leak (Hom.image f (X.cut t)) (Y.cut t)) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((feed X f Y).cut t))
     (@Sub.dim G κ C W (cut 0 t))) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim (Y.cut t)) (@Sub.dim G κ C W (cut 0 t)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@leak_layer G κ C V W X f Y)
      have q4 := fun (q2 : Probe) => Plot.app (@Sub.legal_dim G κ C q2) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q2)
      have q5 := @congrArg _ (Scale.R G → Scale.R G) (tr (feed X f Y)) _ HSub.hSub (lift_layer (feed X f Y) _ q4)
      have q6 := @Piece.integral_sub G (density (feed X f Y) Sub.dim q4) (density Y Sub.dim q4)
      have q7 := Eq.trans (@congr _ _ _ _ (tr Y) _ q5 (lift_layer Y _ q4)) (Eq.symm q6)
      have q12 := fun (q8 : NSA.Obj.El (fixed ℝ)) => have q9 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@leakDensity_val G κ C V W X f Y q8) :); have q10 := (@Piece.sub_val G (density (feed X f Y) Sub.dim q4) (density Y Sub.dim q4) q8 :);
        have q11 := (@congr _ _ _ _ _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((feed X f Y).cut q8)) (@Sub.dim G κ C W (cut 0 q8))) (@HSub.hSub (Scale.R G) (Scale.R G)
        (Scale.R G) _ (Sub.dim (Y.cut q8)) (@Sub.dim G κ C W (cut 0 q8)))) q9 q10 :); (Eq.mpr (id q11) (q0 q8) :)
      have q13 := @Piece.Layer.both G (leakDensity X f Y) (density (feed X f Y) Sub.dim q4 - density Y Sub.dim q4) Eq Piece.Layer.instRuleEqR q12
      exact Eq.mpr (id (congr q1 q7)) q13); intro t); rw [cut_feed,Sub.leak_eq]; ring

theorem leak_d₁ : X.leak f Y = Y.d₁ (X.feed f Y) := by
  rw [leak_tr,d₁_of_le (le_feed _ _ _)]

theorem leak_add_add (Z T) :
    (X+Z).leak f (Y+T) ≤ X.leak f Y + Z.leak f T := by
  have h := tr_mono (feed_le.mpr
    ⟨(X.via_feed f Y).plus (Z.via_feed f T),add_mono (le_feed _ _ _) (le_feed _ _ _)⟩)
  rw [tr_add] at h; simp only [leak_tr,tr_add]; linarith

theorem feed_shift (a ma) :
    (X.shift a ma).feed f (Y.shift a ma) = (X.feed f Y).shift a ma := by ext1; simp

theorem feed_scale (a ma) :
    (X.scale a ma).feed f (Y.scale a ma) = (X.feed f Y).scale a ma := by
  rcases lt_or_ge 0 a with h|h
  · ext1; simp [cut_scale h]
  · simp only [scale_of_nonpos h]; ext1; simp; split <;> simp

@[simp] theorem leak_shift (a ma) :
    (X.shift a ma).leak f (Y.shift a ma) = X.leak f Y := by simp [leak_tr,feed_shift]

@[simp] theorem leak_scale (a ma) :
    (X.scale a ma).leak f (Y.scale a ma) = max (G.res a) 0 * X.leak f Y := by
  simp [leak_tr,feed_scale,mul_sub]

set_option maxHeartbeats 4000000 in
theorem leak_seg (Z T) {a} (l : 0 ≤ a) (r : a ≤ 1) :
    (X.seg Z a).leak f (Y.seg T a) ≤
      (1 - G.res a) * X.leak f Y + G.res a * Z.leak f T := by
  unfold seg; refine (leak_add_add ..).trans ?_
  rw [leak_scale,leak_scale,max_eq_left l,min_eq_left r,
    show max (G.res (1-a)) 0 = 1 - G.res a by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := 1 - a
                                               let q3 := Scale.res G q2
                                               let q4 := 1 - Scale.res G a
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               let q8 := Tropic.Step.one q7
                                               have q13 := fun (q11 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                               let q15 := Tropic.Step.two q7
                                               let q16 := a - Scale.R.val (Scale.res G a)
                                               let q17 := Scale.R.val q3
                                               let q18 := @max (NSA.Obj.El (fixed ℝ)) _ q17 (@Scale.R.val G 0)
                                               let q19 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G a))
                                               let q20 := Tropic.Op.sub q7 q18 q19
                                               let q21 := q2 - q17
                                               let q22 := Tropic.Op.sub q7 q18 q17
                                               let q23 := Tropic.Step.zero q7
                                               let q24 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q16) (Tropic.fork q7 1 (fun h => q8) fun h => q20)) (Tropic.fork q7 4
                                                                                  (Tropic.fork q7 3 (fun h => q19) fun h => Tropic.Op.sub q7 a q8) (Tropic.fork q7 5 (fun h => a) fun h => q2))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h =>
                                                 q21) (Tropic.fork q7 8 (fun h => q22) fun h => q17)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q18) fun h => Scale.R.val (Scale.res G a)) (Tropic.fork q7 12 (fun h =>
                                                 Tropic.Op.sub q7 q18 q23) fun h => q23))) }
                                               have q26 := Tropic.spot_intro q7 q24 4 (Tropic.Op.sub q7 a q8) 23 rfl rfl
                                               have q27 := @Iff.mp (a ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 a q8)) (Tropic.Op.leSub q7 a q8) r
                                               have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl)
                                                 (Tropic.Op.subRow q7 q8 a)
                                               have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q19 _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 23 rfl rfl) q8 _
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (@Tropic.Op.subRow q7 q8 _))) _ q40
                                               have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (@Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _
                                                 (@Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)) _ (@Tropic.Lin.radd q7 q24 q16 _
                                                 (@Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 11 _ 23 rfl rfl) a _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) (@Tropic.Op.subRow q7 a _)))
                                               have q62 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) (Tropic.Op.subRow q7 a q8)
                                               have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q22 _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q17 _
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q18 _ (@Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q17))) _ q62
                                               have q64 := Tropic.Lin.rzPlus _ _ _ q63 _ (@Tropic.Lin.rzPlus q7 q24 _ q40 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)))
                                               have q66 := Tropic.Lin.ofGood _ _ false q18 true _ _ (Tropic.spot_intro q7 q24 13 q23 23 rfl rfl) rfl
                                               have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl)
                                                 (Tropic.Op.subRow q7 q18 q17)
                                               have q69 := Tropic.spot_intro q7 q24 11 (Scale.R.val (Scale.res G a)) 23 rfl rfl
                                               have q70 := Tropic.Op.subRow q7 q8 (Scale.R.val (Scale.res G a))
                                               have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ q69 _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q70
                                               have q72 := Tropic.Lin.rzPlus _ _ _ q71 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q19 _
                                                 (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q19)))
                                               have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _
                                                 (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17))) _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q16 _
                                                 (@Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) _ _ q69 a _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) (@Tropic.Op.subRow q7 a _)))
                                               have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ q40) _ q73
                                               have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q72) _ q74
                                               let q84 := Scale.R.val (max q3 0)
                                               have q121 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzPlus q7 q24 _ q40 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q17 _
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 q17)))
                                               have q134 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q19 _
                                                 (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q18 _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q19)))
                                               have q161 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                                               have q236 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1))) 23 rfl rfl
                                               have q268 := fun (q1 : ¬max q3 0 = q4) => have q81 := (fun (q79 : Tropic.Good q7 false false q20) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 q18 q19) q79)) :);
                                                 have q85 := (fun (q83 : q84 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q4) q83) :); have q86 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ q4) (Iff.mpr (@Iff.refl _) q85) :);
                                                 have q88 := (fun (q82 : ¬Tropic.Cmp q7 (Scale.v G) q8 q20) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q84 - Scale.R.val q4)) (@Iff.refl _) q86 (@Iff.mpr _ _ (@Iff.refl _) q82) :);
                                                 have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Classical.byContradiction q88) q13 (Tropic.Mag.rootMark q7
                                                 (Scale.v G)) :); have q163 := (fun (q9 : ¬Tropic.Good q7 false false a) => have q31 := (fun (q30 : Tropic.Good q7 true true a) => q9 (Tropic.Step.sign_zero q7 a l q30) :); have q33 := (fun
                                                 (q14 : ¬Tropic.Cmp q7 q15 a q8) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q14 :); have q28 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ a _ _ _ q26 q27) :);
                                                 have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ a _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 1 q8 23 rfl rfl) a _
                                                 (@Tropic.spot_intro q7 _ 5 a 23 rfl rfl) (@Tropic.Op.subRow q7 a q8))) _ q28 :); (Tropic.Lin.finish q7 q24 true a true (Tropic.Pack.spot (Nat.pow 23 5))
                                                 (@Tropic.spot_intro q7 _ 5 a 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) q29 0
                                                 (@Tropic.checked q7 q24 _ 23 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl)
                                                 (Classical.byContradiction q33) q9 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q36 := (fun (q10 : ¬Tropic.Cmp q7 (Scale.v G) a q8) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro q7 _ 1 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 a 23 rfl rfl) q10 q13 _ q34 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
                                                 have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a) (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q37 :);
                                                 have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Classical.byContradiction q36) q9 (Tropic.Mag.rootMark q7
                                                 (Scale.v G)) :); have q58 := (fun (q44 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q49 := (fun (q47 : Tropic.Cmp q7 q15 q2 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q24 _ _ q8 _
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q44 q13 _ (@Tropic.Mag.weak q7 q24 _ q15 q2 _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q8 _
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q47 (@Tropic.Step.cmp_z q7 _ q2 q8 q44) (Tropic.Mag.twoMark q7 (Scale.v G))) (@Tropic.checked q7 q24 _ 23 rfl rfl)) :);
                                                 have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q49 :); have q55 := (fun (q46 : ¬Tropic.Cmp q7 q15 q2 a) =>
                                                 have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) q46 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 1))) q50 (Tropic.Pack.spot (Nat.pow 23 5)) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q2 _ (@Tropic.Lin.rzNeg q7 q24 _ q40)) _ q52 :);
                                                 (Tropic.Lin.finish q7 q24 false q2 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 5)))) q53 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q44) :) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7
                                                 (Scale.v G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q44 q13 _
                                                 (Tropic.Mag.plus _ _ _ _ q45 _ q56) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                                 (Classical.byContradiction q58) :); have q60 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q21) (@Iff.refl _) q59 :); have q92 := (fun (q78 : Tropic.Cmp q7 q15 q20 q21) =>
                                                 have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q78 q81 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                 have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q60 (Tropic.Step.cmp_link _ _ _ _ q78 q81) _
                                                 (Tropic.Mag.plus _ _ _ _ q89 _ q90) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q92 :); have q96 := (fun (q94 : Tropic.Cmp q7 q15 q20 q16) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q24 _ _ q16 _
                                                 (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q38 (@Tropic.Step.cmp_link q7 q15 q20 q16 q94 q81) _ (@Tropic.Mag.plus q7 q24 _ _ q89 _
                                                 (@Tropic.Mag.weak q7 q24 _ q15 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q94 q81 (Tropic.Mag.twoMark q7 (Scale.v G))))
                                                 (@Tropic.checked q7 q24 _ 23 rfl rfl)) :); have q97 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 23 7)) q93 (Tropic.Pack.spot (Nat.pow 23 0)) q97 :); have q100 := (fun (q67 : Tropic.Good q7 false false q22) =>
                                                 have q76 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q67 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75)
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q76 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                 (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                 (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q98) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :);
                                                 have q101 := (Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) (Tropic.Op.maxComp q7 q17 q23 q100) :); have q102 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q7 q24 _ q18 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) q23 _ (@Tropic.spot_intro q7 q24 13 q23 23 rfl rfl) q18 _
                                                 (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q23))) _ q102 :); have q105 := (fun (q65 : ¬Tropic.Good q7 false false q18) => Tropic.Lin.finish q7 q24 false q18 true
                                                 (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                                                 (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 12))))) q103 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q65 :); have q106 := (Tropic.Step.of_zero q7 q18 true (Classical.byContradiction q105) :);
                                                 have q107 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q64)
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q107 :); have q116 := (fun (q111 : Tropic.Good q7 true true q22) => have q112 := (Tropic.Step.sign_zero _ q22
                                                 (Tropic.Op.maxX q7 q17 q23) q111 :); have q113 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.ofZero _ _ false q20 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q113 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2))
                                                 (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                                                 (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                 (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q98) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :);
                                                 have q118 := (fun (q61 : ¬Tropic.Promo q7 true q22 q21) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q61 :);
                                                 have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 7))) q109 :); (Tropic.Lin.finish q7 q24 true q22 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q108 _ q110) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q116 :) :); have q119 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118) :); have q127 := (fun
                                                 (q125 : ¬Tropic.Promo q7 false q22 q17) => Tropic.Lin.finish q7 q24 true q22 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (@Tropic.Lin.plus q7 q24 _ q22 _ (@Tropic.Lin.ofZero q7 q24 _ q22 _
                                                 (@Tropic.Lin.rzNeg q7 q24 _ q68)) _ (@Tropic.Lin.plus q7 q24 _ q22 _ (@Tropic.Lin.ofNotPromo q7 q24 q22 _ q17 _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q125) _ q107)) 0
                                                 (@Tropic.checked q7 q24 _ 23 rfl rfl) q116 :); have q128 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q127) :); have q130 := (fun (q120 : ¬Tropic.Cmp q7 q15 q17 q21) =>
                                                 have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q120 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.ofZero _ _ true q17 _ q121) _ q123 :); (Tropic.Lin.finish q7 q24 true q17 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) q124 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q128 :) :);
                                                 have q131 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) _ _
                                                 (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) (Classical.byContradiction q130) (Tropic.Step.cmp_link _ q15 _ _ q131 q100) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q137 := (fun
                                                 (q135 : Tropic.Cmp q7 q15 q20 q18) => Tropic.Step.cmp_link _ _ _ _ q135 q81 (Classical.byContradiction q105) :); have q138 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                 (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q137 :); have q142 := (fun (q133 : ¬Tropic.Cmp q7 q15 q20 q19) => have q139 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q133 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q138 (Tropic.Pack.spot
                                                 (Nat.pow 23 3)) q139 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q140) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :);
                                                 have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) (Classical.byContradiction q142) q81
                                                 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q144 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q142) q81 :); have q148 := (fun (q43 : Tropic.Cmp q7 q15 q19 q17) =>
                                                 have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q43 q144 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                 have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q89 _ q132) _ (Tropic.Mag.plus _ _ _ _ q143 _ q145) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q60 (Tropic.Step.cmp_link _ q15 _ _ q119 q100) _ q146 (@Tropic.checked q7 q24 _ 23 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.ofZero _ _ false q19 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q149 :); have q153 := (fun (q151 : Tropic.Cmp q7 q15 q19 q21) =>
                                                 have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q60 (Tropic.Step.cmp_link _ q15 _ _ q119 q100) _
                                                 (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _ q143 _ (@Tropic.Mag.weak q7 q24 _ q15 q19 _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q21 _
                                                 (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q151 q144 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q152 :) :);
                                                 have q154 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q153 :); have q158 := (fun (q39 : ¬Tropic.Cmp q7 q15 q19 q16) =>
                                                 have q155 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q39 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 7))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q155 :); (Tropic.Lin.finish q7 q24 false q19 true (Tropic.Pack.spot (Nat.pow 23 3))
                                                 (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                                                 (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                 (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q150 _ q156) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q144 :) :);
                                                 have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q144 :); have q160 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _
                                                 (@Tropic.Mag.weak q7 q24 _ q15 q19 _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) (Classical.byContradiction q158) q144 (Tropic.Mag.twoMark q7
                                                 (Scale.v G))) _ q143) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q38 q159 _ q160 q161 :);
                                                 (Tropic.Mag.finish _ _ q162 :) :); have q165 := (fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) a q8) => Tropic.Step.cmp_z _ _ _ _ q5 (Classical.byContradiction q163) :);
                                                 have q166 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a) (Classical.byContradiction q165) :); have q167 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q166 :);
                                                 have q177 := (fun (q175 : Tropic.Cmp q7 q15 q8 a) => Tropic.Step.cmp_link _ _ _ _ q175 q13 (Classical.byContradiction q163) :); have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) q177 :); have q183 := (fun (q174 : ¬Tropic.Promo q7 true q8 q2) => have q179 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q174 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q178 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 6))) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q8 _ q40) _ q180 :); (Tropic.Lin.finish q7 q24 true q8 true (Tropic.Pack.spot (Nat.pow 23 1))
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) q181 0
                                                 (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.pos_one q7) :) :); have q184 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q183) :); have q186 := (fun
                                                 (q173 : Tropic.Cmp q7 q15 q2 a) => Tropic.Step.cmp_link _ _ _ _ q173 (Tropic.Step.cmp_link _ q15 _ _ q184 q13) (Classical.byContradiction q163) :);
                                                 have q187 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 5 a 23 rfl rfl) q186 :); have q191 := (fun (q171 : ¬Tropic.Cmp q7 q15 q2 q8) =>
                                                 have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q171 :); have q188 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 1))) q172 (Tropic.Pack.spot (Nat.pow 23 5)) q187 :); have q189 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q2 _ (@Tropic.Lin.rzNeg q7 q24 _ q40)) _ q188 :);
                                                 (Tropic.Lin.finish q7 q24 false q2 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 1))) (Tropic.Pack.spot (Nat.pow 23 5)))) q189 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) (Tropic.Step.cmp_link _ q15 _ _ q184 q13) :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) (Classical.byContradiction q191) (Tropic.Step.cmp_link _ q15 _ _ q184 q13) (Tropic.Mag.twoMark q7
                                                 (Scale.v G)) :); have q194 := (fun (q170 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) _ _
                                                 (Tropic.spot_intro q7 q24 6 q2 23 rfl rfl) q170 q13 _ q192 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Op.impApp _ _
                                                 (@Scale.res_approx G q2) (Classical.byContradiction q194) :); have q196 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q21) (@Iff.refl _) q195 :); have q204 := (fun
                                                 (q202 : Tropic.Cmp q7 q15 q20 q21) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q24 _ _ q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q8 _
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q196 (@Tropic.Step.cmp_link q7 q15 q20 q21 q202 q81) _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.weak q7 q24 _ q15 q20 _
                                                 (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q202 q81 (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q24 _ 23 rfl rfl)) :);
                                                 have q205 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q204 :); have q208 := (fun (q206 : Tropic.Cmp q7 q15 q20 q16) => Tropic.Mag.finish _ _
                                                 (@Tropic.Mag.forceOut q7 q24 _ _ q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q167 (@Tropic.Step.cmp_link q7 q15 q20 q16 q206 q81) _
                                                 (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.weak q7 q24 _ q15 q20 _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q206 q81
                                                 (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q24 _ 23 rfl rfl)) :); have q209 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q208 :);
                                                 have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q205 (Tropic.Pack.spot (Nat.pow 23 0)) q209 :); have q214 := (fun (q201 : Tropic.Good q7 false false q22) =>
                                                 have q211 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q201 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75)
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q211 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                 (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                 (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q210) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :);
                                                 have q215 := (Tropic.Lin.ofGood _ _ false q18 true _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) (Tropic.Op.maxComp q7 q17 q23 q214) :); have q216 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q7 q24 _ q18 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 12 _ 23 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 13 q23 23 rfl rfl) q18 _
                                                 (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (@Tropic.Op.subRow q7 q18 q23))) _ q216 :); have q219 := (fun (q200 : ¬Tropic.Good q7 false false q18) => Tropic.Lin.finish q7 q24 false q18 true
                                                 (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                                                 (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 12))))) q217 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q200 :); have q220 := (Tropic.Step.of_zero q7 q18 true (Classical.byContradiction q219) :);
                                                 have q221 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q220 :); have q229 := (fun (q224 : Tropic.Good q7 true true q22) =>
                                                 have q225 := (Tropic.Step.sign_zero _ q22 (Tropic.Op.maxX q7 q17 q23) q224 :); have q226 := (Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) q225 :);
                                                 have q227 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q226 :); (Tropic.Lin.finish q7 q24 false q20 true
                                                 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q210) 0
                                                 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q231 := (fun (q198 : ¬Tropic.Promo q7 false q22 q17) => have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q198 :); have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q199 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 10))) q221 :); have q223 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q22 _ (@Tropic.Lin.rzNeg q7 q24 _ q68)) _ q222 :); (Tropic.Lin.finish q7 q24 true q22 true
                                                 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q24 8 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 10))))) q223 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q229 :) :); have q232 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q231) :); have q238 := (fun
                                                 (q197 : ¬Tropic.Cmp q7 q15 q17 q21) => have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q197 :); have q234 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q233 :);
                                                 have q235 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q121) _ q234 :); (Tropic.Lin.finish q7 q24 true q17 false (Tropic.Pack.spot (Nat.pow 23 9))
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) q235 0 q236 q232 :) :);
                                                 have q239 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q231) :); have q240 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238)
                                                 (Tropic.Step.cmp_link _ q15 _ _ q239 q214) :); have q244 := (fun (q242 : Tropic.Cmp q7 q15 q20 q18) => Tropic.Step.cmp_link _ _ _ _ q242 q81 (Classical.byContradiction q219) :);
                                                 have q245 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 10 q18 23 rfl rfl) q244 :); have q249 := (fun (q241 : ¬Tropic.Cmp q7 q15 q20 q19) =>
                                                 have q246 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q241 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 10))) q245 (Tropic.Pack.spot (Nat.pow 23 3)) q246 :); (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q247) 0
                                                 (@Tropic.checked q7 q24 _ 23 rfl rfl) q81 :) :); have q250 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl)
                                                 (Classical.byContradiction q249) q81 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q251 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q249) q81 :); have q255 := (fun
                                                 (q169 : Tropic.Cmp q7 q15 q19 q17) => have q252 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q169 q251
                                                 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q253 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.weak q7 q24 _ q15 q17 _
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) (Classical.byContradiction q238) (Tropic.Step.cmp_link _ q15 _ _ q239 q214)
                                                 (Tropic.Mag.twoMark q7 (Scale.v G)))) _ (Tropic.Mag.plus _ _ _ _ q250 _ q252) :); have q254 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q196 q240 _ q253 (@Tropic.checked q7 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q254 :) :); have q256 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                 (Tropic.spot_intro q7 q24 9 q17 23 rfl rfl) q255 :); have q257 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 9))) q256 :); have q260 := (fun (q258 : Tropic.Cmp q7 q15 q19 q21) => have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) _ _
                                                 (Tropic.spot_intro q7 q24 1 q8 23 rfl rfl) q196 q240 _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _ q250 _ (@Tropic.Mag.weak q7 q24 _ q15 q19 _
                                                 (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q258 q251 (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 23 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q259 :) :); have q261 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 7 q21 23 rfl rfl) q260 :); have q265 := (fun
                                                 (q168 : ¬Tropic.Cmp q7 q15 q19 q16) => have q262 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) q168 :); have q263 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q261 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q262 :); (Tropic.Lin.finish q7 q24 false q19 true (Tropic.Pack.spot
                                                 (Nat.pow 23 3)) (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                 (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q257 _ q263) 0 (@Tropic.checked q7 q24 _ 23 rfl rfl) q251 :) :);
                                                 have q266 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q265) q251 :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                                 (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q167 q266 _ (@Tropic.Mag.plus q7 q24 _ _ q89 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q15 q19 _
                                                 (Tropic.spot_intro q7 q24 3 q19 23 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 23 rfl rfl) (Classical.byContradiction q265) q251 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q250)) q161 :);
                                                 (Tropic.Mag.finish _ _ q267 :)
                                               exact Classical.byContradiction q268),
    max_eq_left (show 0 ≤ G.res a by (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Tropic.Step.one q4
                                      let q7 := Scale.R.val (Scale.res G a)
                                      let q12 := Tropic.Step.two q4
                                      let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7
                                      let q14 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => a - q7) (Tropic.fork q4 1 (fun h => q5) fun h => q13)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7)
                                        fun h => Tropic.Op.sub q4 a q5) (Tropic.fork q4 5 (fun h => a) fun h => Tropic.Step.zero q4)) }
                                      have q16 := Tropic.spot_intro q4 q14 4 (Tropic.Op.sub q4 a q5) 9 rfl rfl
                                      have q17 := @Iff.mp (a ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 a q5)) (Tropic.Op.leSub q4 a q5) r
                                      have q31 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q14 5 a 9 rfl rfl) l
                                      have q42 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7))
                                      have q53 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q4 q14 6 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                      have q54 := Tropic.spot_intro q4 q14 6 (Tropic.Step.zero q4) 9 rfl rfl
                                      have q62 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                      have q64 := fun (q1 : ¬0 ≤ Scale.res G a) => have q9 := (fun (q6 : Tropic.Good q4 false false q7) => have q8 := (@Iff.mpr _ (Tropic.Good q4 true false q7) (@RTrop.le G 0 (Scale.res G a))
                                        (Tropic.Step.of_zero q4 q7 false q6) :); (q1 q8 :) :); have q10 := (Tropic.Step.cmp_link q4 (Scale.v G) q7 q5 (@Scale.R.mod G (Scale.res G a)) q9 :); have q27 := (fun (q2 : ¬Tropic.Cmp q4
                                        (Scale.v G) a q5) => have q22 := (fun (q20 : Tropic.Good q4 true true a) => Tropic.Step.cmp_z _ _ _ _ q2 (Tropic.Step.sign_zero q4 a l q20) :); have q24 := (fun (q11 : ¬Tropic.Cmp q4 q12 a q5) =>
                                        have q15 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) q11 :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) q15
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ _ a _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ a _ (@Tropic.Lin.radd q4 _ _ _
                                        (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) a _ (@Tropic.spot_intro q4 _ 5 a 9 rfl rfl) (@Tropic.Op.subRow q4 a q5))) _ q18 :);
                                        (Tropic.Lin.finish q4 q14 true a true (Tropic.Pack.spot (Nat.pow 9 5)) (@Tropic.spot_intro q4 _ 5 a 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                                        (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 4))))) q19 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q22 :) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 a 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl)
                                        (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q2) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q4 _ 5 a 9 rfl rfl) q2 q10 _ q25 (@Tropic.checked q4 q14 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Op.impApp _ _ (@Scale.res_approx G a)
                                        (Classical.byContradiction q27) :); have q29 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (a - q7)) (@Iff.refl _) q28 :); have q37 := (fun (q35 : Tropic.Good q4 true false q7) => q1 (@Iff.mpr _ _
                                        (@RTrop.le G 0 (Scale.res G a)) q35) :); have q39 := (fun (q30 : ¬Tropic.Promo q4 true q7 (a - q7)) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0
                                        (a - q7) 9 rfl rfl) q30 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q4 q14 _ q7 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 0 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) a _ (Tropic.spot_intro q4 q14 5 a 9 rfl rfl)
                                        (@Tropic.Op.subRow q4 a q7))) _ q33 :); (Tropic.Lin.finish q4 q14 true q7 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q34 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q37 :) :); have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :);
                                        have q46 := (fun (q43 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7) => have q44 := (Tropic.Step.of_zero q4 q7 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q7) q43) :); have q45 := (@Iff.mpr _
                                        (Tropic.Good q4 true false q7) (@RTrop.le G 0 (Scale.res G a)) q44 :); (q1 q45 :) :); have q47 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G a)) (Iff.mpr q42 q46) :); have q49 := (fun
                                        (q41 : ¬Tropic.Cmp q4 (Scale.v G) q5 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q13) (@Iff.refl _) q47 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) (Classical.byContradiction q49) q10 (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                                        have q51 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 0 (a - q7) 9 rfl rfl) q40 q9 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                        have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q10 :); have q59 := (fun (q52 : ¬Tropic.Cmp q4 q12 q13 q7) => have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q54 rfl)
                                        (Tropic.Pack.spot (Nat.pow 9 3)) q55 :); (Tropic.Lin.finish q4 q14 false q13 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q4 q14 _ 9 rfl rfl) q57 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q4 q14 2 q13 9 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q7 9 rfl rfl) (Classical.byContradiction q59) q57 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                        have q61 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q60) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 (a - q7) 9 rfl rfl) _ _
                                        (Tropic.spot_intro q4 q14 1 q5 9 rfl rfl) q29 (Tropic.Step.cmp_link _ q12 _ _ q40 q9) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                      exact Classical.byContradiction q64))]

theorem leak_clamp (a b ma mb) :
    (X.clamp a b ma mb).leak f (Y.clamp a b ma mb) ≤ X.leak f Y := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f ((clamp X a b ma mb).cut t)) ((clamp Y a b ma mb).cut t) ≤ Sub.leak (Hom.image f (X.cut t)) (Y.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @leak_layer G κ C V W (clamp X a b ma mb) f (clamp Y a b ma mb)
      have q2 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q1) (@leak_layer G κ C V W X f Y)
      have q6 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@leakDensity_val G κ C V W (clamp X a b ma mb) f (clamp Y a b ma mb) q3 :); have q5 := (congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q4)
        (@leakDensity_val G κ C V W X f Y q3) :); (Eq.mpr (id q5) (q0 q3) :)
      have q7 := @Piece.Layer.both G (leakDensity (clamp X a b ma mb) f (clamp Y a b ma mb)) (leakDensity X f Y) LE.le Piece.Layer.instRuleLeR q6
      exact Eq.mpr (id q2) q7); intro t); simp only [cut_clamp]; split_ifs <;> simp [Sub.leak_nonneg]

theorem leak_clip (b mb) :
    (X.clip b mb).leak f (Y.clip b mb) ≤ X.leak f Y := leak_clamp ..

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Iso
open NSA
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V W : C.Obj} (u : V ≃ₕ W) (X Y : V.Flag)

@[simp] theorem moment_move (a : V.Sub) :
    (u.move X).moment (u.image a) = X.moment a := by
  unfold Flag.moment; rw [lift_move (l := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto W J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto W J)) (legal_auto
    (Hom.image u.hom a) J)) a_1)) ..]; simp only [← image_inf,dim_image]

@[simp] theorem pair_move : (u.move X).pair (u.move Y) = X.pair Y := by
  unfold Flag.pair; rw [lift_move (l := by exact fun I => Plot.app (Plot.app (Flag.legal_moment I) (legal_auto W I)) (legal_auto (move u Y) I)) ..]; simp

end OAI.NumberTheory.RankCircuits.HX.Obj.Iso
