-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.EllipticRank.XTR.Sector

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Sector

variable (s : V.Sector)

def downMap : CutMap V s.obj := ⟨s.down,s.down_mono,s.down_bot,s.down_top,by exact fun I => Plot.app (Plot.app (legal_down I) (legal_auto V I)) (legal_auto s I)⟩

/-- Induced flag on a sector. -/
def see := s.downMap.map

theorem legal_downMap : Legal (@downMap G κ C) := by unfold downMap; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                       (↑J_1 ⟶ᵢ ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → Sector (x (ieval r j))) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (CutMap.legal_mk J_1)
                                                       (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_obj J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                       (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_down J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                       (plot_id J_1)))) ‹Plot x_1›)) (plot_proof fun (i : NSA.Obj.El ↑J_1) => down_mono (x_1 i))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => down_bot (x_1 i))) (plot_proof fun
                                                       (i : NSA.Obj.El ↑J_1) => down_top (x_1 i))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} (s : Sector V) (I : Probe) => Plot.app
  (Plot.app (legal_down I) (legal_auto V I)) (legal_auto s I)) (x_1 i))
theorem legal_see : Legal (@see G κ C) := by unfold see; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (CutMap.legal_map J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                               (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_obj J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app
  (Plot.app (legal_downMap J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

theorem see_mono : Monotone s.see := s.downMap.map_mono

variable (X Y : V.Flag)

@[simp] theorem see_const (a ma) : s.see (V.const a ma) = s.obj.const a ma :=
  s.downMap.map_const ..
@[simp] theorem see_zero : s.see 0 = 0 := s.downMap.map_zero
@[simp] theorem cut_see (t) : (s.see X).cut t = s.down (X.cut t) := rfl

@[simp] theorem see_shift (a ma) : s.see (X.shift a ma) = (s.see X).shift a ma :=
  s.downMap.map_shift ..
@[simp] theorem see_scale (a ma) : s.see (X.scale a ma) = (s.see X).scale a ma :=
  s.downMap.map_scale ..

theorem see_sub (t : s.obj.Sector) : (s.sub t).see X = t.see (s.see X) := by
  ext1; exact s.sub_down ..

theorem tr_see : (s.see X).tr = X.moment s.hi - X.moment s.lo := by
  unfold Flag.moment
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((see s X).cut t)) (@Sub.dim G κ C (obj s) (Flag.cut 0 t))) (Sub.dim (s.hi ⊓ X.cut t) - Sub.dim
     (s.hi ⊓ Flag.cut 0 t) - (Sub.dim (s.lo ⊓ X.cut t) - Sub.dim (s.lo ⊓ Flag.cut 0 t))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : Probe) => have q2 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (obj s) q1 :); (Plot.app (@Sub.legal_dim G κ C q1) q2 :)
      have q4 := @congrArg _ (Scale.R G → Prop) (Flag.tr (see s X)) _ Eq (Flag.lift_layer (see s X) _ q3)
      have q15 := fun (q5 : Probe) => have q13 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q5.obj)) (q8 : NSA.Obj.El q6.obj → Obj.Sub V) (q9 : Plot q8) => have q10 := (Plot.app (@Sub.legal_dim G κ C q6) (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q6) :); have q11 := (Plot.app (@Sub.legal_inf G κ C q6) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q6) :); have q12 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) s.hi q6 :); (Plot.app q10
        (Plot.app (Plot.app q11 q12) q9) :) :); (@plot_fun q5 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                                                   (fun i b => Sub.dim (s.hi ⊓ b)) q13 :)
      have q16 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (Flag.lift_layer X _ q15)
      have q28 := fun (q17 : Probe) => have q26 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q17.obj)) (q20 : NSA.Obj.El q18.obj → Obj.Sub V) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :);
        have q23 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) s.lo q18 :); have q24 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q18) q22) q23 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q18) q22) (Plot.app q24 q21) :) :);
        (@plot_fun q17 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (s.lo ⊓ b)) q26 :)
      have q29 := @Piece.integral_sub G (Flag.density X (fun b => Sub.dim (s.hi ⊓ b)) q15) (Flag.density X (fun b => Sub.dim (s.lo ⊓ b)) q28)
      have q30 := Eq.trans (congr q16 (Flag.lift_layer X _ q28)) (Eq.symm q29)
      have q33 := fun (q31 : NSA.Obj.El (fixed ℝ)) => have q32 := (@id (@Eq Prop (Piece.Layer.Rule.Goal Eq q31 ((Flag.density (see s X) Sub.dim q3).val q31) ((Flag.density X (fun b => Sub.dim (s.hi ⊓ b)) q15 - Flag.density X (fun b =>
        Sub.dim (s.lo ⊓ b)) q28).val q31)) (@Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Sub.dim ((see s X).cut q31)) (@Sub.dim G κ C (obj s) (Flag.cut 0 q31))) (Sub.dim (s.hi ⊓ X.cut q31) - Sub.dim
        (s.hi ⊓ Flag.cut 0 q31) - (Sub.dim (s.lo ⊓ X.cut q31) - Sub.dim (s.lo ⊓ Flag.cut 0 q31))))) (@congrArg _ Prop _ _ _ (@Piece.sub_val G _ _ q31)) :); (Eq.mpr q32 (q0 q31) :)
      exact Eq.mpr (id (congr q4 q30)) (Piece.Layer.both q33)); intro t)
  rw [cut_see,← see_zero s,cut_see,s.dim_down,s.dim_down]
  simp only [inf_comm _ s.hi, inf_comm _ s.lo]
  ring

theorem mid_of_subobject (h : s.lo = ⊥) :
    (s.see X).mid (s.see Y) ≤ s.see (X.mid Y) := by
  unfold Flag.mid; rw [see_scale]; apply Flag.scale_mono
  intro t; rw [Flag.cut_add_le]
  intro x y e
  rw [← s.up_le_up,up_inf,cut_see,cut_see,cut_see]
  simp only [up_down,h,sup_bot_eq]
  exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
    (Flag.le_cut_add e)) (inf_le_left.trans inf_le_right)

theorem mid_of_quotient (h : s.hi = ⊤) :
    s.see (X.mid Y) ≤ (s.see X).mid (s.see Y) := by
  unfold Flag.mid; rw [see_scale]; apply Flag.scale_mono
  intro t
  rw [← s.up_le_up,cut_see,up_down,h,inf_top_eq]
  refine sup_le ?_ (s.lo_le _)
  rw [Flag.cut_add_le]
  intro x y e
  apply le_trans _ ((s.up_le_up).mpr (Flag.le_cut_add e))
  simp only [up_inf,cut_see,up_down,h,inf_top_eq]
  exact inf_le_inf le_sup_left le_sup_left

theorem leak_down (A B : V.Sub) : (s.down A).leak (s.down B) ≤ A.leak B := by
  rw [← s.leak_up,up_down,up_down]
  apply (Sub.leak_sup_le ..).trans
  simp only [Sub.leak_self,add_zero]
  apply (Sub.leak_inf_le ..).trans
  simp

theorem over_see : (s.see X).over (s.see Y) ≤ X.over Y := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.leak ((see s X).cut t) ((see s Y).cut t) ≤ Sub.leak (X.cut t) (Y.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Flag.over_layer G κ C (obj s) (see s X) (see s Y)
      have q2 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q1) (@Flag.over_layer G κ C V X Y)
      have q6 := fun (q3 : NSA.Obj.El (fixed ℝ)) => have q4 := (@Flag.overDensity_val G κ C (obj s) (see s X) (see s Y) q3 :); have q5 := (congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q4) (@Flag.overDensity_val G κ C V X Y q3) :);
        (Eq.mpr (id q5) (q0 q3) :)
      have q7 := @Piece.Layer.both G (Flag.overDensity (see s X) (see s Y)) (Flag.overDensity X Y) LE.le Piece.Layer.instRuleLeR q6
      exact Eq.mpr (id q2) q7); intro t); exact s.leak_down ..

end Sector

namespace Flag
variable (X Y : V.Flag)

@[simp] theorem tr_mid : (X.mid Y).tr = (X.tr + Y.tr) / 2 := by
  rw [mid,tr_scale,tr_add,show G.res (1/2) = 1/2 by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q3 := Scale.res G (1 / 2)
                                                     let q4 : (Scale.R G) := 1 / 2
                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                     let q7 := Scale.R.val q3
                                                     let q8 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
                                                     let q9 := Tropic.Op.sub q6 q7 q8
                                                     let q10 := 1 / 2 - q7
                                                     let q11 := Tropic.Step.one q6
                                                     let q12 : (Tropic.Basis q6) := { base := nat_lit 9, env := Tropic.fork q6 (nat_lit 1) (Tropic.fork q6 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => q8) (Tropic.fork q6 (nat_lit 2) (fun
                                                       (h : ℕ) => q7) (Tropic.fork q6 (nat_lit 3) (fun (h : ℕ) => q10) fun (h : ℕ) => q11)) }
                                                     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 9 rfl rfl)
                                                       (Tropic.Op.subRow q6 q7 q8)
                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl)
                                                       (Tropic.Op.subRow q6 q8 q7)
                                                     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                     have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q11 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.R.mod G q4))
                                                     have q29 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 9 0)))))) 9 rfl rfl
                                                     have q35 := fun (q1 : ¬q3 = q4) => have q19 := (fun (q17 : Tropic.Good q6 false false q9) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q7 q8) q17)) :);
                                                       have q22 := (fun (q21 : q7 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) q21) :); have q23 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q22) :);
                                                       have q25 := (fun (q20 : ¬Tropic.Cmp q6 (Scale.v G) q11 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q7 - Scale.R.val q4)) (@Iff.refl _) q23 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                       have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 4 q11 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) (Classical.byContradiction q25)
                                                       (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q31 := (fun (q16 : Tropic.Cmp q6 (Tropic.Step.two q6) q9 q10) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) q16 q19 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q11 9 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q16 q19) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :);
                                                       (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q6 q12 false q9 false q10 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) q31 :);
                                                       have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q15) (Tropic.Pack.spot (Nat.pow 9 3)) q32 :);
                                                       (Tropic.Lin.finish q6 q12 false q9 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q33 0
                                                          (@Tropic.checked q6 q12 _ 9 rfl rfl) q19 :)
                                                     exact Classical.byContradiction q35),
    max_eq_left (by norm_num)]
  ring

/-- Jensen excess at a cut. -/
def fat (A : V.Sub) := (X.mid Y).moment A - (X.moment A + Y.moment A) / 2

theorem legal_fat : Legal (@fat G κ C) := by unfold fat; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app
                                               (Plot.app (Plot.app (legal_moment J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                               (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_mid J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                               (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                               (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Scale.legal_div_const 2 J_3) (Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app
  (Plot.app (Plot.app (legal_moment J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_moment J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)))

@[simp] theorem fat_bot : X.fat Y ⊥ = 0 := by simp [fat]
@[simp] theorem fat_top : X.fat Y ⊤ = 0 := by simp [fat]

theorem fat_nonneg (A) : 0 ≤ X.fat Y A := by
  let s : V.Sector := ⟨⊥,A,bot_le⟩
  unfold fat
  rw [sub_nonneg]
  simpa [Sector.tr_see,s] using tr_mono (s.mid_of_subobject X Y rfl)

end Flag

namespace Sector

variable (s : V.Sector) (X Y : V.Flag)

private theorem over_mid : (s.see (X.mid Y)).over ((s.see X).mid (s.see Y)) ≤ X.fat Y s.hi := by
  let d : V.Sector := ⟨⊥,s.hi,bot_le⟩
  let j : d.obj.Sector := ⟨d.down s.lo,⊤,le_top⟩
  conv_lhs =>
    rw [show s = d.sub j from Sector.ext (d.up_down_of_between bot_le s.le).symm rfl,
      see_sub,see_sub,see_sub]
  apply le_trans (Flag.over_anti_right _ (j.mid_of_quotient _ _ rfl))
  apply le_trans (j.over_see ..)
  rw [Flag.over_eq,sup_eq_left.mpr (d.mid_of_subobject X Y rfl)]
  simp [tr_see,d,Flag.fat]

theorem tr_mid_see :
    (s.see (X.mid Y)).tr - ((s.see X).mid (s.see Y)).tr =
      X.fat Y s.hi - X.fat Y s.lo := by
  rw [Flag.tr_mid, tr_see,tr_see,tr_see,Flag.fat,Flag.fat]
  ring

theorem d₁_see_mid : ((s.see X).mid (s.see Y)).d₁ (s.see (X.mid Y)) ≤
    X.fat Y s.hi + X.fat Y s.lo := by
  have h := s.over_mid X Y
  rw [Flag.over_eq] at h
  rw [Flag.d₁,Flag.over_eq,Flag.over_eq,sup_comm]
  linarith only [h,s.tr_mid_see X Y]

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
