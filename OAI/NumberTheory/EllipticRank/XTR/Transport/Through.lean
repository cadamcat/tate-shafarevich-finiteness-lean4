-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Guard
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Focus

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {h l h' l' : V.Sector}

def mass (h : V.Sector) := (v.pass h).dim / O.dim

theorem mass_nn (h) : 0 ≤ v.mass h :=
  div_nonneg (Sub.dim_nonneg _) O.dim_nonneg

theorem mass_le (h) : v.mass h ≤ 1 := by
  unfold mass
  rcases O.dim_nonneg.eq_or_lt with e | e
  · simp [← e]
  exact (div_le_one e).mpr (Sub.dim_le _)

@[simp] theorem mass_south : v.mass v.south = 0 := by simp [mass]
theorem mass_north (p : 0 < O.dim) : v.mass v.north = 1 := by simp [mass,p.ne']

theorem mass_mono (th : v.Tight h) (tl : v.Tight l) (s : h ≤ l) :
    v.mass h ≤ v.mass l :=
  div_le_div_of_nonneg_right (Sub.dim_mono (v.pass_mono th tl s)) O.dim_nonneg

theorem mass_balance (th : v.Tight h) (tl : v.Tight l) :
    v.mass (h ⊓ l) + v.mass (h ⊔ l) = v.mass h + v.mass l := by
  unfold mass
  rw [v.pass_inf th tl,v.pass_sup th tl,←add_div,Sub.dim_inf_add_sup,add_div]

def raw (h l : V.Sector) := h.lo.leak l.hi / v.unit

theorem raw_eq (h l) :
    v.raw h l = ((h ⊔ l).lo.leak l.hi) / v.unit := by
  rw [raw, Sub.leak_eq, Sub.leak_eq,Sector.lo_sup,sup_assoc,sup_eq_right.mpr l.le]

theorem raw_nn (h l) : 0 ≤ v.raw h l :=
  div_nonneg (Sub.leak_nonneg ..) v.unit_pos.le

theorem raw_mod (bh : v.Bound h) (bl : v.Bound l) :
    G.Mod (v.raw h l).val :=
  (v.width_mod bl.1 bh.2).mono v.coarse

theorem raw_submod (h l h' l') :
    v.raw (h ⊓ h') (l ⊓ l') + v.raw (h ⊔ h') (l ⊔ l') ≤ v.raw h l + v.raw h' l' := by
  unfold raw
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ v.unit_pos.le
  simp only [Sector.lo_inf,Sector.lo_sup,Sector.hi_inf,Sector.hi_sup,Sub.leak_eq]
  rw [sup_sup_sup_comm]
  have b : h.lo ⊓ h'.lo ⊔ (l.hi ⊓ l'.hi) ≤ (h.lo ⊔ l.hi) ⊓ (h'.lo ⊔ l'.hi) :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  linarith only [Sub.dim_mono b,l.hi.dim_inf_add_sup l'.hi,
    (h.lo ⊔ l.hi).dim_inf_add_sup (h'.lo ⊔ l'.hi)]

/-- Through-width (unit-normalized at actual, divided by compiled dimension). -/
def flow (h l) := G.res (v.raw h l).val / O.dim

theorem flow_nn (bh : v.Bound h) (bl : v.Bound l) : 0 ≤ v.flow h l :=
  div_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Scale.res G (Scale.R.val (raw v h l))
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  let q6 := Scale.R.val q2
                  have q7 := Tropic.Op.subRow q5 (Tropic.Step.zero q5) (Scale.R.val (raw v h l))
                  let q8 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                  let q9 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (Scale.R.val (raw v h l))
                  let q10 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => Scale.R.val (raw v h l) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q8)) (Tropic.fork q5 4
                    (Tropic.fork q5 3 (fun h => q6) fun h => q9) (Tropic.fork q5 5 (fun h_1 => Scale.R.val (raw v h l)) fun h => Tropic.Step.zero q5)) }
                  have q11 := Tropic.spot_intro q5 q10 5 (Scale.R.val (raw v h l)) 11 rfl rfl
                  have q12 := Tropic.spot_intro q5 q10 6 (Tropic.Step.zero q5) 11 rfl rfl
                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 4 q9 11 rfl rfl) _ _ q11 _ _ q12 q7
                  have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q10 0 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q6 11 rfl rfl) _ _ q11 (Tropic.Op.subRow q5 (Scale.R.val (raw v h l)) q6)
                  have q15 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                  have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                  have q17 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q12 q16)
                  have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                  have q21 := @Iff.mp _ (Tropic.Good q5 true false (Scale.R.val (raw v h l))) (@RTrop.le H 0 (raw v h l)) (@raw_nn G H D κ C κ₂ E V O v h l)
                  have q22 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q20) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q11 q21)
                  have q23 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q9 _ (@Tropic.Lin.rzNeg q5 q10 _ q13)) _ q22
                  have q25 := fun (q19 : ¬Tropic.Good q5 true true q9) => Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q10 4 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 11 6))) (Tropic.Pack.spot (Nat.pow 11 5)))) q23 0 (@Tropic.checked q5 q10 _ 11 rfl rfl) q19
                  have q27 := fun (q18 : Tropic.Promo q5 true q6 q9) => Tropic.Step.promo_sign _ _ _ _ q18 (Classical.byContradiction q25)
                  have q28 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 4 q9 11 rfl rfl) q27
                  let q38 := Tropic.Step.two q5
                  have q39 := Tropic.spot_intro q5 q10 1 (Tropic.Step.one q5) 11 rfl rfl
                  have q48 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (Scale.R.val (raw v h l) - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@raw_mod G H D κ C κ₂ E V O v h l bh bl))
                  have q51 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q8 _ (Tropic.spot_intro q5 q10 2 q8 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 3 q6 11 rfl rfl) _ _ q12
                    (@Tropic.Op.subRow q5 _ q6)))
                  have q59 := Tropic.spot_intro q5 q10 0 (Scale.R.val (raw v h l) - q6) 11 rfl rfl
                  have q60 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                  have q62 := fun (q1 : ¬0 ≤ q2) => have q31 := (fun (q30 : Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q30) :); have q33 := (fun (q3 : ¬Tropic.Promo q5 true q6 (Scale.R.val (raw v h l) - q6)) =>
                    have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (@Tropic.Lin.ofNotPromo q5 q10 q6 _ _ _
                    (@Tropic.spot_intro q5 q10 0 _ 11 rfl rfl) q3) :); (Tropic.Lin.finish q5 q10 true q6 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q29) 0 (@Tropic.checked q5 q10 _ 11 rfl rfl) q31 :) :); have q34 := (Tropic.Step.promo_cmp _ _ _ _
                    (Classical.byContradiction q33) :); have q37 := (fun (q35 : Tropic.Good q5 false false q6) => have q36 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q5 q6 false q35) :);
                    (q1 q36 :) :); have q44 := (fun (q41 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q42 := (Tropic.Step.of_zero q5 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q6) q41) :); have q43 := (@Iff.mpr _
                    (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) q42 :); (q1 q43 :) :); have q45 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q44) :); have q47 := (fun (q40 : ¬Tropic.Cmp q5 (Scale.v G)
                    (Tropic.Step.one q5) q8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q8) (@Iff.refl _) q45 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q10 2 q8 11 rfl rfl)
                    (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q48) :);
                    have q56 := (fun (q50 : ¬Tropic.Cmp q5 q38 q8 q6) => have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 3 q6 11 rfl rfl) q50 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ false q8 true _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 11 3)) q52 :); (Tropic.Lin.finish q5 q10 false q8 true (Tropic.Pack.spot (Nat.pow 11 2))
                    (Tropic.spot_intro q5 q10 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q53) 0 (@Tropic.checked q5 q10 _ 11 rfl rfl) q54 :) :);
                    have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q6 11 rfl rfl) (Classical.byContradiction q56) q54 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                    have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q10 _ q38 q6 _ (Tropic.spot_intro q5 q10 3 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 0 _ 11 rfl rfl) q34 q37 (@Tropic.Mag.twoMark q5 _)) _ q57 :);
                    have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ q39 q48 (Tropic.Step.cmp_link _ q38 _ _ q34 q37) _ (Tropic.Mag.plus _ _ _ _ q49 _ q58) q60 :); (Tropic.Mag.finish _ _ q61 :)
                  exact Classical.byContradiction q62)) O.dim_nonneg

@[simp] theorem flow_self (h) : v.flow h h = 0 := by
  simp [flow,raw,Sub.leak_eq_zero.mpr h.le]

theorem flow_submod (th : v.Tight h) (tl : v.Tight l)
    (th' : v.Tight h') (tl' : v.Tight l') :
    v.flow (h ⊓ h') (l ⊓ l') + v.flow (h ⊔ h') (l ⊔ l') ≤ v.flow h l + v.flow h' l' := by
  have m {x y} (a : v.Tight x) (b : v.Tight y) := v.raw_mod (bound_tight a) (bound_tight b)
  unfold flow
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ O.dim_nonneg
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (raw v (h ⊓ h') (l ⊓ l'))
   let q3 := Scale.res G q2
   let q4 := Scale.R.val (raw v (h ⊔ h') (l ⊔ l'))
   let q5 := Scale.res G q4
   let q6 := q3 + q5
   let q7 := Scale.res G (Scale.R.val (raw v h l))
   let q8 := Scale.res G (Scale.R.val (raw v h' l'))
   let q9 := q7 + q8
   have q10 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.R.val (raw v h' l'))) (m th' tl')
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   let q14 := Scale.R.val (raw v h' l') - Scale.R.val q8
   have q15 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q14) (@Iff.refl _) q10
   let q17 := Scale.R.val q3
   let q18 := Scale.R.val q5
   let q19 := Tropic.Op.sub q12 (q17 + q18) (Scale.R.val q7 + Scale.R.val q8)
   let q20 := q2 - q17
   let q21 := q4 - q18
   let q22 := Scale.R.val (raw v h l) - Scale.R.val q7
   have q23 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 3 q17 37 rfl rfl
   have q24 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 4 q18 37 rfl rfl
   have q25 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 5 (q17 + q18) 37 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 (@Eq.refl (Hy ℝ) (q17 + q18))
   have q27 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 6 (Scale.R.val q7) 37 rfl rfl
   have q28 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 7 (Scale.R.val q8) 37 rfl rfl
   have q29 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 8 (Scale.R.val q7 + Scale.R.val q8) 37 rfl rfl
   have q30 := @Eq.refl (Hy ℝ) (Scale.R.val q7 + Scale.R.val q8)
   have q31 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30)
   have q32 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 9 q2 37 rfl rfl
   have q33 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 10 q4 37 rfl rfl
   have q34 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 11 (q2 + q4) 37 rfl rfl
   have q35 := Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q34 (@Eq.refl (Hy ℝ) (q2 + q4))
   have q36 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 12 (Scale.R.val (raw v h l)) 37 rfl rfl
   have q37 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 13 (Scale.R.val (raw v h' l')) 37 rfl rfl
   have q38 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 14 (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) 37 rfl rfl
   have q39 := @Eq.refl (Hy ℝ) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l'))
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q39)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 _ _ (@Tropic.Lin.radd q12 _ q19 _ (@Tropic.spot_intro q12 _ 2 q19 37 rfl rfl) _ _ q29 _ _ q25 (@Tropic.Op.subRow q12 _ _))) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q31) _ q41
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 _ _ _ (@Tropic.spot_intro q12 _ 15 _ 37 rfl rfl) _ _ q38 _ _ q34 (@Tropic.Op.subRow q12 _ _)) _ (@Tropic.Lin.rzNeg q12 _ _ (@Tropic.Lin.radd q12 _ q20 _
     (@Tropic.spot_intro q12 _ 16 q20 37 rfl rfl) q17 _ q23 q2 _ q32 (@Tropic.Op.subRow q12 q2 q17)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 _ _ (@Tropic.Lin.radd q12 _ q21 _ (@Tropic.spot_intro q12 _ 17 q21 37 rfl rfl) q18 _ q24 q4 _ q33 (@Tropic.Op.subRow q12 q4 q18))) _ (@Tropic.Lin.rzPlus q12 _ _
     (@Tropic.Lin.radd q12 _ q22 _ (@Tropic.spot_intro q12 _ 18 q22 37 rfl rfl) _ _ q27 _ _ q36 (@Tropic.Op.subRow q12 _ _)) _ (@Tropic.Lin.radd q12 _ q14 _ (@Tropic.spot_intro q12 _ 0 q14 37 rfl rfl) _ _ q28 _ _ q37
     (@Tropic.Op.subRow q12 _ _)))
   have q45 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44)
   have q46 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 15 (Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l'))) 37 rfl rfl
   have q47 := @Iff.mp (Scale.R.val (raw v (h ⊓ h') (l ⊓ l') + raw v (h ⊔ h') (l ⊔ l')) ≤ Scale.R.val (raw v h l + raw v h' l')) (Tropic.Good q12 true true (Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l'))))
     (@Tropic.Op.leSub q12 _ _) (@Iff.mp _ _ (@RTrop.le H _ _) (@raw_submod G H D κ C κ₂ E V O v h l h' l'))
   have q49 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (m (tight_inf _ th th') (tight_inf _ tl tl'))
   have q50 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q20) (@Iff.refl _) q49
   let q52 := Scale.R.val q6
   let q53 := Scale.R.val q9
   let q56 := Tropic.Step.two q12
   have q66 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (m (tight_sup _ th th') (tight_sup _ tl tl'))
   have q67 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q21) (@Iff.refl _) q66
   have q68 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 1 q13 37 rfl rfl
   have q69 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 2 q19 37 rfl rfl
   have q74 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 16 q20 37 rfl rfl
   have q81 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 17 q21 37 rfl rfl
   have q83 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.R.val (raw v h l))) (m th tl)
   have q84 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q22) (@Iff.refl _) q83
   have q88 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 18 q22 37 rfl rfl
   have q97 := Tropic.spot_intro q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                          (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                          (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) 0 q14 37 rfl rfl
   have q99 := Tropic.checked q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q19) fun h => q17)) (Tropic.fork q12 5
                                       (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7) (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8))))
                                       (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h =>
     Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l')))
     (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h => q22)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) 37 rfl rfl
   have q101 := fun (q1 : ¬q6 ≤ q9) => have q55 := (fun (q51 : Tropic.Good q12 false false q19) => have q54 := (@Iff.mpr (q52 ≤ q53) (Tropic.Good q12 true true q19) (@Tropic.Op.leSub q12 _ _) (Tropic.Step.of_zero _ _ true q51) :); (q1
     (Iff.mpr (@RTrop.le G q6 q9) q54) :) :); have q62 := (fun (q59 : q52 = q53) => have q60 := (@Iff.mp (q52 = q53) (Tropic.Good q12 false false q19) (@Tropic.Op.eqSub q12 _ _) q59 :); have q61 := (@Iff.mpr (q52 ≤ q53)
     (Tropic.Good q12 true true q19) (@Tropic.Op.leSub q12 _ _) (Tropic.Step.of_zero _ _ true q60) :); (q1 (Iff.mpr (@RTrop.le G q6 q9) q61) :) :); have q63 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q6 q9) (Iff.mpr (@Iff.refl _) q62) :);
     have q65 := (fun (q58 : ¬Tropic.Cmp q12 (Scale.v G) q13 q19) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q52 - q53)) (@Iff.refl _) q63 (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q69
     (Classical.byContradiction q65) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.rootMark q12 (Scale.v G)) :); have q73 := (fun (q48 : Tropic.Promo q12 false q19 q20) => have q57 := (Tropic.Step.cmp_link _ q56 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q48) q55 :); have q71 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.weak q12 _ _ q56 q19 _ q69 q20 _ (@Tropic.spot_intro q12 _ 16 q20 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) q55
     (@Tropic.Mag.twoMark q12 _)) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 16 q20 37 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 1 q13 37 rfl rfl) q50 q57 _ q71 (@Tropic.checked q12 _ _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ q72 :) :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q46 q47) (Tropic.Pack.spot (Nat.pow 37 16))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q73) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q45) _ q75 :); have q80 := (fun (q77 : Tropic.Promo q12 false q19 q21) =>
     have q78 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) q55 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 17 q21 37 rfl rfl) _ _ q68 q67 q78 _ (@Tropic.Mag.plus q12 _ _ _ q70 _
     (@Tropic.Mag.weak q12 _ _ q56 q19 _ q69 q21 _ (@Tropic.spot_intro q12 _ 17 q21 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q77) q55 (@Tropic.Mag.twoMark q12 _))) (@Tropic.checked q12 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :);
     have q87 := (fun (q82 : Tropic.Promo q12 true q19 q22) => have q85 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q82) q55 :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q12 _ 18 q22 37 rfl rfl) _ _ q68 q84 q85 _ (@Tropic.Mag.plus q12 _ _ _ q70 _ (@Tropic.Mag.weak q12 _ _ q56 q19 _ q69 q22 _ (@Tropic.spot_intro q12 _ 18 q22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q82) q55
     (@Tropic.Mag.twoMark q12 _))) (@Tropic.checked q12 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q93 := (fun (q91 : Tropic.Good q12 true true q19) => q1 (@Iff.mpr _ _ (@RTrop.le G q6 q9) (@Iff.mpr _ _
     (@Tropic.Op.leSub q12 _ _) q91)) :); have q95 := (fun (q16 : ¬Tropic.Promo q12 true q19 q14) => have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q88 q87)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) (@Tropic.Lin.ofNotPromo q12 _ q19 _ q14 _ (@Tropic.spot_intro q12 _ 0 q14 37 rfl rfl) q16) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 17))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q81 q80) _ q89 :); (Tropic.Lin.finish q12 ({ base := 37, env := Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h =>
                                                                                       q19) fun h => q17)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q18) fun h => q17 + q18) (Tropic.fork q12 6 (fun h => Scale.R.val q7)
                                                                                       (Tropic.fork q12 7 (fun h => Scale.R.val q8) fun h => Scale.R.val q7 + Scale.R.val q8)))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9
     (fun h => q2) fun h => q4) (Tropic.fork q12 11 (fun h => q2 + q4) (Tropic.fork q12 12 (fun h_1 => Scale.R.val (raw v h l)) fun h => Scale.R.val (raw v h' l')))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h_1 => Scale.R.val
     (raw v h l) + Scale.R.val (raw v h' l')) fun h_1 => Tropic.Op.sub q12 (q2 + q4) (Scale.R.val (raw v h l) + Scale.R.val (raw v h' l'))) (Tropic.fork q12 16 (fun h => q20) (Tropic.fork q12 17 (fun h => q21) fun h =>
     q22)))) }) true q19 true (Tropic.Pack.spot (Nat.pow 37 2)) (@Tropic.spot_intro q12 _ 2 q19 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot
     (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16))
     (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))
     (Tropic.Pack.spot (Nat.pow 37 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))))
     (Tropic.Lin.plus _ _ _ _ _ q76 _ q90) 0 (@Tropic.checked q12 _ _ 37 rfl rfl) q93 :) :); have q96 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95) :); have q98 := (Tropic.Mag.plus _ _ _ _ q70 _
     (@Tropic.Mag.weak q12 _ _ q56 q19 _ q69 q14 _ q97 q96 q55 (@Tropic.Mag.twoMark q12 _)) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ q97 _ _ q68 q15 (Tropic.Step.cmp_link _ q56 _ _ q96 q55) _ q98 q99 :);
     (Tropic.Mag.finish _ _ q100 :)
   exact Classical.byContradiction q101)

theorem flow_ge (th : v.Tight h) (tl : v.Tight l) :
    v.mass h - v.mass l ≤ v.flow h l := by
  have tt := v.tight_sup th tl
  refine (sub_le_sub_right (v.mass_mono th tt le_sup_left) _).trans ?_
  rw [mass,mass,← sub_div,flow]
  apply div_le_div_of_nonneg_right _ O.dim_nonneg
  have e := v.width tl tt le_sup_right
  rw [← v.raw_eq] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Sub.dim (v.pass (h ⊔ l)) - Sub.dim (v.pass l)
   let q3 := Scale.R.val (raw v h l)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := Scale.R.val (Scale.res G q3)
   let q8 := q3 - q7
   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (@raw_mod G H D κ C κ₂ E V O v h l (@bound_tight G H D κ C κ₂ E V O v h th) (@bound_tight G H D κ C κ₂ E V O v l tl)))
   let q11 := Tropic.Op.sub q5 (Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) q7
   let q12 := Scale.R.val q2
   have q13 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0
     (q12 - q3)))) }) 2 q11 17 rfl rfl
   have q14 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0
     (q12 - q3)))) }) 3 q7 17 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0 (q12 - q3)))) }) 4
     (Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) 17 rfl rfl
   have q16 := Tropic.Op.subRow q5 (Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) q7
   have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16)
   have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 q3 17 rfl rfl) _ _ q15 (@Tropic.Op.subRow q5 _ q3)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 17 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 _ q8 _ (@Tropic.spot_intro q5 _ 0 q8 17 rfl rfl) q7 _ q14 q3 _ (@Tropic.spot_intro q5 _ 6 q3 17 rfl rfl) (@Tropic.Op.subRow q5 q3 q7))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q19
   let q26 := Tropic.Step.two q5
   have q39 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0 (q12 - q3)))) }) 8
     (max 0 (q12 - q3)) 17 rfl rfl
   have q40 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0
     (q12 - q3)))) }) 1 q6 17 rfl rfl
   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (max 0 (q12 - q3))) (@Iff.refl _) e
   have q42 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0 (q12 - q3)))) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q46 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0 (q12 - q3)))) }) 7
     (Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) 17 rfl rfl
   have q47 := Tropic.Op.maxY q5 (Tropic.Step.zero q5) (q12 - q3)
   have q48 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0
     (q12 - q3)))) }) 0 q8 17 rfl rfl
   have q57 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 =>
     Scale.R.val (Sub.dim (v.pass (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0 (q12 - q3)))) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q59 := fun (q1 : ¬q2 ≤ Scale.res G q3) => have q25 := (fun (q22 : Tropic.Good q5 false false q11) => have q23 := (@Iff.mpr (q12 ≤ q7) (Tropic.Good q5 true true q11) (@Tropic.Op.leSub q5 _ q7) (Tropic.Step.of_zero _ _ true q22) :);
     (q1 (Iff.mpr (@RTrop.le G q2 (Scale.res G q3)) q23) :) :); have q33 := (fun (q29 : q12 = q7) => have q30 := (@Iff.mp (q12 = q7) (Tropic.Good q5 false false q11) (@Tropic.Op.eqSub q5 _ q7) q29 :); have q31 := (@Iff.mpr (q12 ≤ q7)
     (Tropic.Good q5 true true q11) (@Tropic.Op.leSub q5 _ q7) (Tropic.Step.of_zero _ _ true q30) :); (q1 (Iff.mpr (@RTrop.le G q2 (Scale.res G q3)) q31) :) :); have q34 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 (Scale.res G q3)) (Iff.mpr
     (@Iff.refl _) q33) :); have q36 := (fun (q28 : ¬Tropic.Cmp q5 (Scale.v G) q6 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q12 - q7)) (@Iff.refl _) q34 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 1 q6 17 rfl rfl) _ _ q13 (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q44 := (fun (q21 : Tropic.Promo q5 true q11 (max 0 (q12 - q3))) =>
     have q27 := (Tropic.Step.cmp_link _ q26 _ _ (@Tropic.Step.promo_cmp q5 q11 _ _ q21) q25 :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.weak q5 _ _ q26 q11 _ q13 _ _ (@Tropic.spot_intro q5 _ 8 _ 17 rfl rfl)
     (@Tropic.Step.promo_cmp q5 q11 _ _ q21) q25 (@Tropic.Mag.twoMark q5 _)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q40 q41 q27 _ q38 q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q11 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q44) :); have q52 := (fun (q50 : Tropic.Good q5 true true q11) => q1 (@Iff.mpr _ _ (@RTrop.le G q2
     (Scale.res G q3)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q7) q50)) :); have q54 := (fun (q10 : ¬Tropic.Promo q5 true q11 q8) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7))
     (Tropic.Lin.ofGood _ _ true q11 false _ _ q46 q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q10) :); (Tropic.Lin.finish q5
     ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q6) (Tropic.fork q5 2 (fun h => q11) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h_1 => Scale.R.val (Sub.dim (v.pass
     (h ⊔ l))) - Scale.R.val (Sub.dim (v.pass l))) fun h => q12 - q3) (Tropic.fork q5 6 (fun h => q3) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (max 0 (q12 - q3)) (q12 - q3)) fun h => max 0 (q12 - q3)))) }) true q11 true
     (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q5 _ 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q49) 0 (@Tropic.checked q5 _ _ 17 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q54) :); have q56 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.weak q5 _ _ q26 q11 _ q13 q8 _ q48 q55 q25 (@Tropic.Mag.twoMark q5 _)) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q40 q9
     (Tropic.Step.cmp_link _ q26 _ _ q55 q25) _ q56 q57 :); (Tropic.Mag.finish _ _ q58 :)
   exact Classical.byContradiction q59)

theorem flow_leg {I : NSA.Obj.{0}} [Testable I] {x y : I → V.Sector}
    (a : Legal x) (b : Legal y) (c : ∀ i, v.Bound (x i)) (d : ∀ i, v.Bound (y i)) :
    Legal (fun i => v.flow (x i) (y i)) := by
  let z i := G.res (v.raw (x i) (y i)).val
  have lg : Legal z := lowerLeg v.fine (by unfold raw; exact fun I_1 => plot_fun fun J r x_1 a_1 => Plot.app (Scale.legal_div_const v.unit J) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto V J)) (Plot.app (Plot.app
    (Sector.legal_lo J) (legal_auto V J)) (Plot.app (a J) ‹Plot x_1›))) (Plot.app (Plot.app (Sector.legal_hi J) (legal_auto V J)) (Plot.app (b J) ‹Plot x_1›)))) (fun i => v.raw_mod (c i) (d i))
  change Legal (fun i => z i / O.dim)
  exact fun I_1 =>
          plot_fun fun J r x a => Plot.app (Scale.legal_div_const (dim O) J) (Plot.app (lg J) ‹Plot x›)

theorem flow_bound (live : ¬ D.Tiny O.dim.val) :
    D.Mod (v.flow v.north v.south).val := by
  unfold flow raw; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := Sub.leak v.north.lo v.south.hi
                    let q3 := Scale.R.val (q2 / v.unit)
                    let q4 := Scale.res G q3
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Scale.R.val q2 / Scale.R.val v.unit
                    let q9 := Tropic.Step.one q7
                    let q11 := Scale.R.val q4
                    let q15 := q3 - q11
                    have q16 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) 1 q9 15 rfl rfl
                    have q17 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) 6 q8 15 rfl rfl
                    have q18 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (Scale.v D))
                    have q20 := Tropic.checked q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) 15 rfl rfl
                    have q22 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) 5 (q11 / Scale.R.val (dim O)) 15 rfl rfl
                    have q25 := Tropic.checked q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                    let q32 := Tropic.Step.two q7
                    have q33 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q15 _ (@Tropic.spot_intro q7 _ 0 q15 15 rfl rfl) q11 _ (@Tropic.spot_intro q7 _ 4 q11 15 rfl rfl) q8 _ q17
                      (@Tropic.Op.subRow q7 q8 q11)))
                    have q37 := fun (q35 : ¬Tropic.Cmp q7 (Scale.v D) q9 (Scale.R.val (dim O))) => @Iff.mp _ (¬¬Grow (Scale.v D) 1 (Scale.R.val (dim O))) (Iff.refl (¬Scale.Tiny D (Scale.R.val (dim O)))) live (@Iff.mpr _ _ (@Iff.refl _) q35)
                    have q39 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) 2 (Scale.R.val (dim O)) 15 rfl rfl
                    have q40 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) 3 (Tropic.Op.inv q7 (Scale.R.val (dim O))) 15 rfl rfl
                    have q41 := @Eq.refl (Hy ℝ) (Tropic.Op.inv q7 (Scale.R.val (dim O)))
                    have q48 := Tropic.spot_intro q7 ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
                      Tropic.Op.inv q7 (Scale.R.val (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) 0 q15 15 rfl rfl
                    have q59 := fun (q1 : ¬Scale.Mod D (Scale.R.val (q4 / dim O))) => have q13 := (fun (q10 : Tropic.Good q7 false false q11) => Tropic.Step.cmp_z q7 (Scale.v D) (q11 / Scale.R.val (dim O)) q9 q1
                      (@Tropic.Step.prod_left q7 q11 _ _ (@Tropic.Op.divRow q7 q11 _) q10) :); have q14 := (Tropic.Step.cmp_link q7 (Scale.v G) q11 q9 (@Scale.R.mod G q4) q13 :); have q23 := (Tropic.Step.cmp_z q7 (Scale.v D)
                      (q11 / Scale.R.val (dim O)) q9 q1 :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q16 (@Scale.R.mod G (q4 / dim O)) q23 (Tropic.Mag.leftMark _ _ _ _ q18) :);
                      have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q22 q1 q14 _ q24 q25 :); have q28 := (fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q8 q9) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q16
                      (@bound G H κ C κ₂ E D V O v) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.rightMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q5 q14 _ q19 q20 :); (Tropic.Mag.finish _ _
                      (Tropic.Mag.joinOut _ _ _ _ q21 q26) :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q28) :); have q30 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q15)
                      (@Iff.refl _) q29 :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q14 :); have q42 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q39 _ _ q40 q41 q38) :);
                      have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v D) _ q42) _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofMul q7 _ q11 _ (@Tropic.spot_intro q7 _ 4 q11 15 rfl rfl) _ _ q40 _ _ q22
                      (@Tropic.Op.divRow q7 q11 _) q23)) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q16)) _ q43 :); have q47 := (fun (q34 : Tropic.Cmp q7 q32 q11 q8) =>
                      have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q8 _ q17 q9 _ q16 (@bound G H κ C κ₂ E D V O v) (@Tropic.Step.cmp_link q7 q32 q11 q8 q34 q13) (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.plus q7 _ _ _
                      (@Tropic.Mag.weak q7 _ _ _ q9 _ q16 _ _ q39 (Classical.byContradiction q37) q14 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q32 q11 _ (@Tropic.spot_intro q7 _ 4 q11 15 rfl rfl) q8 _ q17 q34 q13
                      (@Tropic.Mag.twoMark q7 _))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q22 q1 q14 _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) (@Tropic.checked q7 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :);
                      have q51 := (fun (q31 : ¬Tropic.Cmp q7 q32 q11 q15) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q47) (Tropic.Pack.spot
                      (Nat.pow 15 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q48 q31) :); (Tropic.Lin.finish q7
                      ({ base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q15) (Tropic.fork q7 1 (fun h => q9) fun h => Scale.R.val (dim O))) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Tropic.Op.inv q7 (Scale.R.val
                      (dim O))) fun h => q11) (Tropic.fork q7 5 (fun h => q11 / Scale.R.val (dim O)) fun h => q8)) }) false q11 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q7 _ 4 q11 15 rfl rfl) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q49) 0 (@Tropic.checked q7 _ _ 15 rfl rfl) q13 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _
                      (Classical.byContradiction q51) q13 :); have q53 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) (Scale.v D)) _ q42 :); have q54 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) (Scale.v D)) _
                      (@Tropic.Mag.ofMul q7 _ q11 _ (@Tropic.spot_intro q7 _ 4 q11 15 rfl rfl) _ _ q40 _ _ q22 (@Tropic.Op.divRow q7 q11 _) q23) :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _
                      (@Tropic.Mag.ofOne q7 _ _ q16)) _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q7 _ _ _ q9 _ q16 _ _ q22 q1 q14) _ (@Tropic.Mag.plus q7 _ _ _
                      (@Tropic.Mag.weak q7 _ _ _ q9 _ q16 _ _ q39 (Classical.byContradiction q37) q14 (Tropic.Mag.rightMark _ _ _ _ q18)) _ (@Tropic.Mag.weak q7 _ _ q32 q11 _ (@Tropic.spot_intro q7 _ 4 q11 15 rfl rfl) q15 _ q48
                      (Classical.byContradiction q51) q13 (@Tropic.Mag.twoMark q7 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q30 q52 _
                      (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q7 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q26) :)
                    exact Classical.byContradiction q59)

theorem dim_pos (live : ¬ D.Tiny O.dim.val) : 0 < O.dim :=
  by (set_option backward.isDefEq.respectTransparency false in
      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
      let q5 := Tropic.Step.one q4
      have q8 := fun (q6 : ¬Tropic.Cmp q4 (Scale.v D) q5 (Scale.R.val (dim O))) => @Iff.mp _ (¬¬Grow (Scale.v D) 1 (Scale.R.val (dim O))) (Iff.refl (¬Scale.Tiny D (Scale.R.val (dim O)))) live (@Iff.mpr _ _ (@Iff.refl _) q6)
      have q12 := @Iff.mp _ (Tropic.Good q4 true false (Scale.R.val (dim O))) (@RTrop.le G 0 (dim O)) (@dim_nonneg G κ C O)
      have q17 := fun (q1 : ¬0 < dim O) => have q11 := (fun (q9 : ¬Tropic.Good q4 true true (Scale.R.val (dim O))) => have q10 := (Iff.mpr (@RTrop.lt G 0 (dim O)) (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q9) :); (q1 q10 :) :);
        have q13 := (Tropic.Step.sign_zero _ _ q12 (Classical.byContradiction q11) :); have q15 := (fun (q2 : ¬Tropic.Good q4 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q2 q13 :);
        have q16 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q15) :); (Tropic.Step.pos_one _ q16 :)
      exact Classical.byContradiction q17)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
