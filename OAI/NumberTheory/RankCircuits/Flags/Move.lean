-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Leakage
public import OAI.NumberTheory.RankCircuits.HX.Iso

/-!
# Moving flags by isomorphisms
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj} (u : V ≃ₕ W) (X Y : V.Flag)

namespace Iso

def cutMap : CutMap V W :=
  ⟨u.image,fun _ _ => u.hom.image_mono,by simp,u.surjective.range,by exact fun I => Plot.app (Plot.app (Plot.app (Hom.legal_image I) (legal_auto V I)) (legal_auto W I)) (legal_auto u.hom I)⟩

/-- Move a flag by an isomorphism. For automorphisms also `u • X`.
Use `Flag.smul_eq` to change to this form. -/
def move := u.cutMap.map X

set_option maxHeartbeats 20000000 in
theorem legal_cutMap : Legal (@cutMap G κ C) := by unfold cutMap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                     (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (CutMap.legal_mk J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                        (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.app (Plot.app
                                                        (Hom.legal_image J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app
                                                        (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.app (Plot.app (legal_hom J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                        (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                        (plot_id J_2) :) :) :) a_2 :) :) :) (plot_proof fun i => cutMap._proof_3 (x_2 i)) :) (plot_proof fun i => cutMap._proof_1 (x_2 i)) :) (plot_proof fun i => cutMap._proof_4 (x_2 i)) :)
                                                        (plot_proof fun i => cutMap._proof_2 (x_2 i)) :)
theorem legal_move : Legal (@move G κ C) := by unfold move; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                 (CutMap.legal_map J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                 (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_cutMap J_3) (Plot.app
                                                 (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3)
                                                 (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3

@[simp] theorem cut_move (t) : (u.move X).cut t = u.image (X.cut t) := rfl

theorem lift_move (h : W.Sub → G.R) (l : Legal h) :
    (u.move X).lift h = X.lift (fun a => h (u.image a)) := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h ((move u X).cut t) - h (Flag.cut 0 t) = h (Hom.image u.hom (X.cut t)) - h (Hom.image u.hom (Flag.cut 0 t)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := Flag.lift_layer (move u X) _ (fun (q1 : Probe) => l q1)
      have q13 := fun (q3 : Probe) => have q11 := (fun (q4 : Probe) (q5 : NSA.Obj.El (Arr q4.obj q3.obj)) (q6 : NSA.Obj.El q4.obj → Obj.Sub V) (q7 : Plot q6) => have q8 := (Plot.app (@Hom.legal_image G κ C q4) (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q4) :); have q9 := (Plot.app q8 (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) W q4) :); have q10 := (@legal_auto _ _ _ (@Hom.instAllLegal G κ C V W) u.hom q4 :); (Plot.app (l q4) (Plot.app
        (Plot.app q9 q10) q7) :) :); (@plot_fun q3 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i a =>
                                        h (Hom.image u.hom a)) q11 :)
      have q14 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q2) (Flag.lift_layer X _ q13)
      have q17 := fun (q16 : Probe) => l q16
      have q19 := fun (q15 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q15 ((Flag.density (move u X) h q17).val q15) ((Flag.density X (fun a => h (Hom.image u.hom a)) q13).val q15)) (q0 q15)
      exact Eq.mpr (id q14) (Piece.Layer.both q19)); intro t); rw [cut_move,Flag.cut_zero,Flag.cut_zero]
  split
  · rw [show u.image ⊤ = ⊤ from u.surjective.range]
  · simp

@[simp] theorem move_refl : (refl V).move X = X := by ext1; simp
@[simp] theorem move_trans (v : W ≃ₕ U) : (u.trans v).move X = v.move (u.move X) :=
  by ext1; simp

@[simp] theorem symm_move_move : u.symm.move (u.move X) = X := by rw [← move_trans]; simp
@[simp] theorem move_symm_move (Z) : u.move (u.symm.move Z) = Z := by rw [← move_trans]; simp

theorem move_mono : Monotone u.move := u.cutMap.map_mono

@[simp] theorem move_le_move : u.move X ≤ u.move Y ↔ X ≤ Y :=
  forall_congr' fun _ => u.image_le_image
@[simp] theorem move_inj : u.move X = u.move Y ↔ X = Y := by
  simp only [le_antisymm_iff,move_le_move]
@[simp] theorem move_inf : u.move (X ⊓ Y) = u.move X ⊓ u.move Y := by ext1; simp [image_inf]
@[simp] theorem move_sup : u.move (X ⊔ Y) = u.move X ⊔ u.move Y := by ext1; simp [Hom.image_sup]
@[simp] theorem move_zero : u.move 0 = 0 := u.cutMap.map_zero
@[simp] theorem move_const (a ma) : u.move (V.const a ma) = W.const a ma := u.cutMap.map_const ..
@[simp] theorem move_shift (a ma) : u.move (X.shift a ma) = (u.move X).shift a ma :=
  u.cutMap.map_shift ..
@[simp] theorem move_scale (a ma) : u.move (X.scale a ma) = (u.move X).scale a ma :=
  u.cutMap.map_scale ..
@[simp] theorem tr_move : (u.move X).tr = X.tr := by rw [Flag.tr,u.lift_move (l := by exact fun I => Plot.app (Sub.legal_dim I) (legal_auto W I)) X _,Flag.tr]; simp
@[simp] theorem over_move : (u.move X).over (u.move Y) = X.over Y := by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak ((move u X).cut t) ((move u Y).cut t) = Sub.leak (X.cut t) (Y.cut t) from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@Flag.over_layer G κ C W (move u X) (move u Y))
                                                                            have q5 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@Flag.overDensity_val G κ C W (move u X) (move u Y) q2 :); have q4 := (congr (@congrArg _
                                                                              (Scale.R G → Prop) _ _ Eq q3) (@Flag.overDensity_val G κ C V X Y q2) :); (Eq.mpr (id q4) (q0 q2) :)
                                                                            have q6 := @Piece.Layer.both G (Flag.overDensity (move u X) (move u Y)) (Flag.overDensity X Y) Eq Piece.Layer.instRuleEqR q5
                                                                            exact Eq.mpr (id (congr q1 (@Flag.over_layer G κ C V X Y))) q6); intro t); simp
@[simp] theorem d₁_move : (u.move X).d₁ (u.move Y) = X.d₁ Y := by simp [Flag.d₁]

theorem leak_eq_over (Z) : X.leak u.hom Z = (u.move X).over Z := by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image u.hom (X.cut t)) (Z.cut t) = Sub.leak ((move u X).cut t) (Z.cut t) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@Flag.leak_layer G κ C V W X u.hom Z)
                                                                        have q2 := id (congr q1 (@Flag.over_layer G κ C W (move u X) Z))
                                                                        have q6 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@congrArg _ (Scale.R G → Prop) _ _ Eq (@Flag.leakDensity_val G κ C V W X u.hom Z q3) :); have q5 := (congr q4
                                                                          (@Flag.overDensity_val G κ C W (move u X) Z q3) :); (Eq.mpr (id q5) (q0 q3) :)
                                                                        have q7 := @Piece.Layer.both G (Flag.leakDensity X u.hom Z) (Flag.overDensity (move u X) Z) Eq Piece.Layer.instRuleEqR q6
                                                                        exact Eq.mpr q2 q7); intro t); rfl

theorem leak_move (f : W ⟶ₕ U) (Z) : (u.move X).leak f Z = X.leak (f.comp u.hom) Z :=
  by (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f ((move u X).cut t)) (Z.cut t) = Sub.leak (Hom.image (Hom.comp f u.hom) (X.cut t)) (Z.cut t) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@Flag.leak_layer G κ C W U (move u X) f Z)
         have q2 := @Flag.leak_layer G κ C V U X (Hom.comp f u.hom) Z
         have q7 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@Flag.leakDensity_val G κ C V U X (Hom.comp f u.hom) Z q3 :); have q5 := (@Flag.leakDensity_val G κ C W U (move u X) f Z q3 :); have q6 := (congr (@congrArg _
           (Scale.R G → Prop) _ _ Eq q5) q4 :); (Eq.mpr (id q6) (q0 q3) :)
         have q8 := @Piece.Layer.both G (Flag.leakDensity (move u X) f Z) (Flag.leakDensity X (Hom.comp f u.hom) Z) Eq Piece.Layer.instRuleEqR q7
         exact Eq.mpr (id (congr q1 q2)) q8); intro t); simp [Hom.image_comp]

theorem leak_move_right (f : U ⟶ₕ W) (Z : U.Flag) :
    Z.leak f (u.move X) = Z.leak (u.symm.hom.comp f) X := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak (Hom.image f (Z.cut t)) ((move u X).cut t) = Sub.leak (Hom.image (Hom.comp (symm u).hom f) (Z.cut t)) (X.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ (Scale.R G → Prop) _ _ Eq (@Flag.leak_layer G κ C U W Z f (move u X))
      have q2 := @Flag.leak_layer G κ C U V Z (Hom.comp (symm u).hom f) X
      have q7 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@Flag.leakDensity_val G κ C U V Z (Hom.comp (symm u).hom f) X q3 :); have q5 := (@Flag.leakDensity_val G κ C U W Z f (move u X) q3 :); have q6 := (congr (@congrArg _
        (Scale.R G → Prop) _ _ Eq q5) q4 :); (Eq.mpr (id q6) (q0 q3) :)
      have q8 := @Piece.Layer.both G (Flag.leakDensity Z f (move u X)) (Flag.leakDensity Z (Hom.comp (symm u).hom f) X) Eq Piece.Layer.instRuleEqR q7
      exact Eq.mpr (id (congr q1 q2)) q8); intro t); rw [← u.symm.leak_image]; simp [Hom.image_comp]

@[simp] theorem move_add : u.move (X+Y) = u.move X + u.move Y := by
  ext1; apply eq_of_forall_ge_iff
  intro a; simp only [cut_move,Hom.image_le,Flag.cut_add_le,← image_inf]

@[simp] theorem move_seg (t) : u.move (X.seg Y t) = (u.move X).seg (u.move Y) t := by
  simp [Flag.seg]

variable (a b : V.Aut)

@[simp] theorem move_one : (1 : V.Aut).move X = X := move_refl X
@[simp] theorem move_mul : (a*b).move X = a.move (b.move X) := move_trans ..
@[simp] theorem move_inv_move : a⁻¹.move (a.move X) = X := symm_move_move ..
@[simp] theorem move_move_inv : a.move (a⁻¹.move X) = X := move_symm_move ..

end Iso

namespace Flag

theorem On.move {X : V.Flag} {s} (h : X.On s) : (u.move X).On s := h.map u.cutMap
theorem Within.move {X : V.Flag} {a b} (h : X.Within a b) : (u.move X).Within a b :=
  h.map u.cutMap

instance : MulAction V.Aut V.Flag where
  smul := Iso.move
  one_smul := Iso.move_one
  mul_smul _ _ _ := Iso.move_mul ..

theorem smul_eq (a : V.Aut) : a • X = a.move X := rfl

theorem legal_smul : Legal (fun (V : C.Obj) (a : V.Aut) (X : V.Flag) => a • X) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app
                                                                                       (Iso.legal_move J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                                                       (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2)
                                                                                       (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) a_2

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
