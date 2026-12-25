-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.RankCircuits.Rectangle.Notch
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval

/-!
# Notched suffix
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp)

def clip (a : ℕˢ) : (u.z.X (lip s)).Sub :=
  (u.z.res (lip s) (u.z.notch (lip s) a)).ker

theorem ker_le {v w : Slot} (hw : w ≤ lip s) (h : v ≤ w) :
    (u.z.res (lip s) w).ker ≤ (u.z.res (lip s) v).ker := by
  rw [←u.z.res_comp (u.lip_live _) hw h]
  intro _ x hx
  simp [Hom.mem_ker, Hom.mem_ker.mp hx]

theorem clip_anti : Antitone (u.clip s) :=
  fun _ _ h => u.ker_le s (u.z.notch_le ..) (u.z.notch_mono _ h)

theorem ker_width {v : Slot} (h : v ≤ lip s) :
    (u.z.res (lip s) v).ker.dim = u.z.G.res (lip s).mu - u.z.G.res v.mu := by
  rw [eq_sub_iff_add_eq, ← u.z.dim_X (u.lip_live _), ← u.z.dim_X ((u.lip_live _).mono h)]
  simpa [Hom.range_eq_top_iff.mpr (u.z.res_surj (u.lip_live _) h)]
    using (u.z.res (lip s) v).dim_ker_add_range

theorem clip_width (a) :
    (u.clip s a).dim = u.z.G.res (lip s).mu - u.z.G.res (u.z.notch (lip s) a).mu :=
  u.ker_width s (u.z.notch_le ..)

theorem clip_zero : u.clip s 0 = ⊤ := by
  apply HX.Obj.Sub.eq_of_le_of_dim_ge le_top
  rw [u.clip_width, u.z.notch_zero_mu, sub_zero, ←u.z.dim_X (u.lip_live _)]
  exact le_rfl

variable {s} {t : Stamp}

private theorem clip_data (h : t.Thin s) :
    let v := u.z.notch (lip s) ((lip t).m u.z.n)
    lip t ≤ v ∧ u.z.G.res v.mu = u.z.G.res (lip t).mu := by
  have e : (lip t).I = (lip s).I := by (suffices q0 : t.toBand = s.toBand from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                           have q2 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip t) _ (fun i => t) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp t)
                                           have q3 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip t)) _ q2
                                           have q4 := Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) q1 (@Transfer.tr_std ShelfModel.Stage.first Stamp s)
                                           have q5 := Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (lip s)) _ q4
                                           have q6 := Transfer.tr_eq _ _ (Slot.I (lip t)) (Slot.I (lip s)) _ _ q3 q5
                                           exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); exact h.1
  have c : 0 ≤ (u.z.notch (lip s) ((lip t).m u.z.n)).t - (lip t).t ∧
      (u.z.notch (lip s) ((lip t).m u.z.n)).t - (lip t).t ≤ 1 / u.z.n := by
    rw [u.z.notch_t]
    have p := u.z.n_pos
    (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → 0 ≤ min s.t (max (Nat.cast (Stamp.m t capture)) 1 / Nat.cast capture) - t.t ∧ min s.t (max (Nat.cast
       (Stamp.m t capture)) 1 / Nat.cast capture) - t.t ≤ 1 / Nat.cast capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q5 := (z u).n
        let q10 := fixed ℝ
        let q12 := Slot.m (lip t) q5
        let q13 : (Hy ℝ) := hnatCast q12
        let q14 := max q13 1
        let q15 : (Hy ℝ) := hnatCast q5
        let q16 := q14 / q15
        let q17 := min (Slot.t (lip s)) q16
        have q18 := @instSubHy._proof_1 ℝ Real.instSub q17 (Slot.t (lip t))
        have q19 := @instMinHy._proof_1 ℝ Real.instMin (Slot.t (lip s)) q16
        have q23 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q14 q15
        have q41 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q15
        have q51 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q49 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ q2 q4 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q48 := (fun
          (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Stamp s) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (Slot.t._proof_1 (lip s)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Slot.t (lip s)) _ (fun i => s.t) (@Transfer.Prog.models_empty q8.stage) q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
          (Slot.m._proof_1 (lip t) q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ _ t)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => Stamp.m t (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _ (fun i => Nat.cast (Stamp.m t (q2 (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q8.stage ℝ 1) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q13 1) _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q14 _ (fun i => max (Nat.cast (Stamp.m t (q2 (q8.run i)))) 1) (@Transfer.Prog.models_empty q8.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q5 _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q15 _ (fun i => Nat.cast (q2 (q8.run i))) q30 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q16 _ (fun i => max (Nat.cast (Stamp.m t (q2
          (q8.run i)))) 1 / Nat.cast (q2 (q8.run i))) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q33) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q17 _ (fun i => min s.t (max (Nat.cast (Stamp.m t (q2
          (q8.run i)))) 1 / Nat.cast (q2 (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip t) _ (fun i => t)
          (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Stamp t) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip t)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Slot.t
          (lip t)) _ (fun i => t.t) q35 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q17 - Slot.t (lip t)) _ (fun i => min s.t (max (Nat.cast (Stamp.m t (q2 (q8.run i)))) 1 / Nat.cast (q2 (q8.run i))) - t.t) q11
          (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q38) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ q41 _ (@Transfer.Prog.models_push _ _ _ q10 _ q15 _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 1)) q32) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q17 - Slot.t (lip t)) _
          (fun i => min s.t (max (Nat.cast (Stamp.m t (q2 (q8.run i)))) 1 / Nat.cast (q2 (q8.run i))) - t.t) (@Transfer.Prog.models_empty q8.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q38) :); have q44 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q10 _ (1 / q15) _ (fun i => 1 / Nat.cast (q2 (q8.run i))) q43 q42 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q47 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q40 q45) (fun
          (q46 : ShelfModel.Sample) => q0 _ (q9 q46)) :); (Transfer.doneBase q8.stage _ q47 :) :); (Transfer.dischargeProof _ _ _ p _ q7 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :)
        exact Transfer.doneClose _ _ q51); clear p; intro capture p)
    have hp := Nat.cast_pos (α:=ℝ) |>.mpr p
    rw [Stamp.m]
    constructor
    · rw [sub_nonneg, le_min_iff, le_div_iff₀ hp, mul_comm t.t]
      exact ⟨h.2, le_max_of_le_left (Nat.le_ceil _)⟩
    · rw [sub_le_iff_le_add]
      apply min_le_of_right_le
      rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm t.t, add_comm]
      exact max_le (Nat.ceil_lt_add_one (mul_nonneg hp.le t.t_pos.le)).le
        (le_add_of_nonneg_left (mul_nonneg hp.le t.t_pos.le))
  constructor
  · rw [Slot.le_def, u.z.notch_I,e,HB.subset]
    exact ⟨⟨le_rfl,le_rfl⟩,sub_nonneg.mp c.1⟩
  unfold Slot.mu Slot.ell
  rw [u.z.notch_I, ←e]
  have mod₀ : u.z.G.Mod (lip t).t := by rw [lip_t]; (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := (z u).toSettings
                                                     have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Scale.v q2.r
                                                     let q7 := Tropic.Step.one q5
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q9 := Tropic.Step.cmp_link q5 q6 q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std t.t }) 0 q7 5 rfl rfl
                                                     have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std t.t }) 1 (std t.t) 5 rfl rfl
                                                     have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std t.t }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                     have q16 := fun (q1 : ¬Scale.Mod q2.G (std t.t)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.G) (std t.t) q7 q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                       (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std t.t)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.G)) :);
                                                       have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                     exact Classical.byContradiction q16)
  have mod₁ : u.z.G.Mod (u.z.notch (lip s) ((lip t).m u.z.n)).t := by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := (z u).toParams
                                                                       let q3 := q2.toSettings
                                                                       let q4 := q3.G
                                                                       let q5 := q3.n
                                                                       let q6 := Slot.t (Params.notch q2 (lip s) (Slot.m (lip t) q5))
                                                                       have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                       let q10 := Scale.v q3.r
                                                                       let q11 := Tropic.Step.one q9
                                                                       have q12 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                       have q13 := Tropic.Step.cmp_link q9 q10 q10 q11 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                       let q14 := Scale.v q4
                                                                       let q15 := Slot.t (lip t)
                                                                       have q16 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 0 q11 27 rfl rfl
                                                                       have q17 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.ofOne _ _ _ q16)
                                                                       have q18 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.sharp) (hnatCast q5) (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                       have q19 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 2 (hnatCast q5) 27 rfl rfl
                                                                       have q20 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 3 (Tropic.Op.inv q9 (hnatCast q5)) 27 rfl rfl
                                                                       have q21 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q9 (hnatCast q5))
                                                                       have q22 := Tropic.Mag.ofInv _ _ _ _ q19 _ _ q20 q21 (Tropic.Step.cmp_z _ _ _ _ q18)
                                                                       have q23 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                       have q24 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.sharp) (hnatCast q3.T) q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                                       have q25 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 4 (hnatCast q3.T) 27 rfl rfl
                                                                       have q26 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 5 ((hnatCast q3.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 27 rfl rfl
                                                                       have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast q3.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :)
                                                                       have q28 := Tropic.Mag.ofPow _ _ _ _ q25 _ _ q26 _ q27 (Tropic.Step.cmp_z _ _ _ _ q24)
                                                                       have q29 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q28)
                                                                       have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 5) _ (Tropic.Mag.plus _ _ _ _ q23 _ q29)
                                                                       have q33 := fun (q31 : (Tropic.Good q9 false false (hnatCast q3.T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q24 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ _ 3 q27) q31)
                                                                       have q34 := Tropic.Mag.strong _ _ q14 _ _ _ q26 _ _ q19 q18 q33
                                                                       let q36 := Tropic.Step.two q9
                                                                       have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 _ _ _ (@Tropic.spot_intro q9 _ 8 _ 27 rfl rfl) _ _ q20 1 1 (@Tropic.Op.scaleMul q9 q11 _ _ 1 1
                                                                         (@Tropic.Op.divRow q9 q11 _) (@Tropic.Op.oneRow q9)))
                                                                       have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 8 _ 27 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q9 _ 6 _ 27 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                                                                       have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 6 _ 27 rfl rfl) q15 _ (@Tropic.spot_intro q9 _ 7 q15 27 rfl rfl) q6 _
                                                                         (@Tropic.spot_intro q9 _ 1 q6 27 rfl rfl) (@Tropic.Op.subRow q9 q6 q15)) _ q38
                                                                       have q43 := fun (q41 : Tropic.Good q9 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q9 true true q15) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q15) (Slot.t_pos
                                                                         (lip t)) (Tropic.Step.of_zero q9 q15 true q41)
                                                                       have q44 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 7 q15 27 rfl rfl) _ _ q16 mod₀ q43 (Tropic.Mag.rootMark q9 q14)
                                                                       have q47 := fun (q45 : Tropic.Good q9 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q6) (@Slot.t_pos _)
                                                                         (Tropic.Step.of_zero q9 q6 true q45)
                                                                       have q48 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 1 q6 27 rfl rfl
                                                                       have q49 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 7 q15 27 rfl rfl
                                                                       have q54 := Tropic.spot_intro q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                              hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) 9 (Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)) 27 rfl rfl
                                                                       have q55 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5))) (@Tropic.Op.leSub q9 _ _) (@And.right _ _ c)
                                                                       have q62 := Tropic.checked q9 (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h =>
                                                                                                           hnatCast q5) (Tropic.fork q9 3 (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6
                                                                         (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15) (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h =>
                                                                         Tropic.Op.sub q9 (q6 - q15) (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 5) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 27 4)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 27 0)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))))) 27 rfl rfl
                                                                       have q64 := fun (q1 : ¬Scale.Mod q4 q6) => have q52 := (fun (q40 : Tropic.Cmp q9 q36 q6 q15) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q49 q40 q47
                                                                         (Tropic.Mag.twoMark q9 q14) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q9 _ 1 q6 27 rfl rfl) q1 q13 _
                                                                         (Tropic.Mag.plus _ _ _ _ q44 _ q50) (@Tropic.checked q9 _ _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.plus q9
                                                                         (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => hnatCast q5) (Tropic.fork q9 3
                                                                               (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15)
                                                                         (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h => Tropic.Op.sub q9 (q6 - q15)
                                                                         (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) true q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                                         (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 27 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                                         (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Lin.ofZero _ _ true q6 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 27 7))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q49 q52) :); have q58 := (fun (q35 : ¬Tropic.Cmp q9 q36 q6 (Tropic.Op.inv q9 (hnatCast q5))) =>
                                                                         have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q35) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q54 q55) :); (Tropic.Lin.finish q9
                                                                         (({ base := 27, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => hnatCast q5) (Tropic.fork q9 3
                                                                               (fun h => Tropic.Op.inv q9 (hnatCast q5)) fun h => hnatCast q3.T))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => hnatCast q3.T ^ 4) fun h => q6 - q15)
                                                                         (Tropic.fork q9 7 (fun h => q15) (Tropic.fork q9 8 (fun h => 1 / hnatCast q5) fun h => Tropic.Op.sub q9 (q6 - q15)
                                                                         (1 / hnatCast q5)))) } : (Tropic.Basis q9)) :) true q6 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q9 _ 1 q6 27 rfl rfl) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 1) (Tropic.Pack.swap
                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q9 _ _ 27 rfl rfl) (@Iff.mp _ _
                                                                         (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q6) (@Slot.t_pos _)) :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q6 27 rfl rfl) _ _ q20
                                                                         (Classical.byContradiction q58) q47 (Tropic.Mag.twoMark q9 q14) :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 _ q14 _
                                                                         (@Tropic.Mag.strong q9 _ q14 _ q11 _ q16 _ _ q25 q24 q13) 4) _ q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q34 _ q60) :);
                                                                         have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q48 q1 q13 _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                                                                       exact Classical.byContradiction q64)
  apply (Scale.res_eq_iff (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := (z u).toParams
                               let q3 := q2.toSettings
                               let q4 := q3.G
                               let q5 := Slot.t (Params.notch q2 (lip s) (Slot.m (lip t) q3.n))
                               let q6 := HB.ell (Slot.I (lip t))
                               let q7 := q5 * q6
                               have q8 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                               have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                               let q11 := Scale.v q3.r
                               let q12 := Tropic.Step.one q10
                               have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                               have q14 := Tropic.Step.cmp_link q10 q11 q11 q12 (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q13)
                               let q15 := Scale.v q4
                               have q16 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) 0 q12 11 rfl rfl
                               have q17 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q16)
                               have q20 := fun (q18 : Tropic.Good q10 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q10 true true q5) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q5) (@Slot.t_pos _) (Tropic.Step.of_zero q10 q5 true q18)
                               have q23 := fun (q21 : Tropic.Good q10 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q10 true true q6) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q6) (HB.ell_pos (Slot.I (lip t)))
                                 (Tropic.Step.of_zero q10 q6 true q21)
                               have q24 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) 2 q5 11 rfl rfl
                               have q25 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) 3 q6 11 rfl rfl
                               have q26 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) 1 q7 11 rfl rfl
                               have q27 := Tropic.Mag.ofMul _ _ _ _ q24 _ _ q25 _ _ q26 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7) (Tropic.Step.prod_nz q10 q5 q6 q7 rfl q20 q23)
                               have q28 := Tropic.Mag.ofUnit q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q17
                               have q29 := Tropic.Mag.ofUnit _ _ q15 _ q27
                               have q31 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 4 _ 11 rfl rfl) q6 _ q25 q12 _ q16 (@Tropic.Op.subRow q10 q12 q6)))
                               have q34 := fun (q32 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q12 q6)) => @Iff.mp (q6 < 1) _ (Tropic.Op.ltNot q10 q6 q12) (Slot.ell_lt (lip t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q12 q6)
                                 (@Tropic.Step.sign_cover q10 _ q32))
                               have q35 := Tropic.spot_intro q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) 4 (Tropic.Op.sub q10 q12 q6) 11 rfl rfl
                               have q36 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q35 (Classical.byContradiction q34)
                               have q39 := fun (q30 : ¬Tropic.Cmp q10 (Tropic.Step.two q10) q6 q12) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q30) (Tropic.Pack.spot (Nat.pow 11 4)) q36 :);
                                 (Tropic.Lin.finish q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                    Tropic.Op.sub q10 q12 q6)) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 3)) q25 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                    (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4))))
                                    (Tropic.Lin.plus _ _ _ _ _ q31 _ q37) 0 (@Tropic.checked q10 _ _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q6) (HB.ell_pos (Slot.I (lip t)))) :)
                               have q40 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q16 (Classical.byContradiction q39) q23 (Tropic.Mag.twoMark q10 q15)
                               have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q15 q15 q5 _ q24 q12 _ q16 mod₁ q20 (@Tropic.Mag.rootMark q10 q15)) _ q40
                               have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) _ q41
                               have q43 := Tropic.checked q10 ({ base := 11, env := Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q5) (Tropic.fork q10 3 (fun h => q6) fun h =>
                                 Tropic.Op.sub q10 q12 q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                               have q45 := fun (q1 : ¬Scale.Mod q4 q7) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q26 q1 q14 _ q42 q43 :); (Tropic.Mag.finish _ _ q44 :)
                               exact Classical.byContradiction q45)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := (z u).toSettings
                                                                          let q3 := q2.G
                                                                          let q4 := Slot.t (lip t)
                                                                          let q5 := HB.ell (Slot.I (lip t))
                                                                          have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                          let q9 := Scale.v q2.r
                                                                          let q10 := Tropic.Step.one q8
                                                                          have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                          have q12 := Tropic.Step.cmp_link q8 q9 q9 q10 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                          let q13 := Scale.v q3
                                                                          have q14 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) 0 q10 11 rfl rfl
                                                                          have q15 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q14)
                                                                          let q17 := Tropic.Step.zero q8
                                                                          have q19 := fun (q16 : Tropic.Good q8 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q17 q4) (Slot.t_pos (lip t))
                                                                            (Tropic.Step.of_zero q8 q4 true q16)
                                                                          have q22 := fun (q20 : Tropic.Good q8 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q8 true true q5) (Tropic.Op.ltNot q8 q17 q5) (HB.ell_pos (Slot.I (lip t)))
                                                                            (Tropic.Step.of_zero q8 q5 true q20)
                                                                          have q23 := Tropic.Step.prod_nz q8 q4 q5 (q4 * q5) rfl q19 q22
                                                                          have q24 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) 2 q4 11 rfl rfl
                                                                          have q25 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) 3 q5 11 rfl rfl
                                                                          have q26 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) 1 (q4 * q5) 11 rfl rfl
                                                                          have q27 := Tropic.Mag.ofMul _ _ _ _ q24 _ _ q25 _ _ q26 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q4 * q5)) q23
                                                                          have q28 := Tropic.Mag.ofUnit q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q15
                                                                          have q29 := Tropic.Mag.ofUnit _ _ q13 _ q27
                                                                          have q31 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 4 _ 11 rfl rfl) q5 _ q25 q10 _ q14
                                                                            (@Tropic.Op.subRow q8 q10 q5)))
                                                                          have q34 := fun (q32 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q10 q5)) => @Iff.mp (q5 < 1) _ (Tropic.Op.ltNot q8 q5 q10) (Slot.ell_lt (lip t)) (@Iff.mpr _ _
                                                                            (@Tropic.Op.leSub q8 q10 q5) (@Tropic.Step.sign_cover q8 _ q32))
                                                                          have q35 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) 4 (Tropic.Op.sub q8 q10 q5) 11 rfl rfl
                                                                          have q36 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q35 (Classical.byContradiction q34)
                                                                          have q39 := fun (q30 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q5 q10) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                            (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q30) (Tropic.Pack.spot (Nat.pow 11 4)) q36 :);
                                                                            (Tropic.Lin.finish q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4) (Tropic.fork q8 3
                                                                               (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 3)) q25 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q37) 0
                                                                               (@Tropic.checked q8 _ _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q17 q5) (HB.ell_pos (Slot.I (lip t)))) :)
                                                                          have q40 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q14 (Classical.byContradiction q39) q22 (Tropic.Mag.twoMark q8 q13)
                                                                          have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q13 q13 q4 _ q24 q10 _ q14 mod₀ q19 (@Tropic.Mag.rootMark q8 q13)) _ q40
                                                                          have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) _ q41
                                                                          have q43 := Tropic.checked q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4 * q5) (Tropic.fork q8 2 (fun h => q4)
                                                                            (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Op.sub q8 q10 q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                                            (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                                          have q45 := fun (q1 : ¬Scale.Mod q3 (q4 * q5)) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q26 q1 q12 _ q42 q43 :); (Tropic.Mag.finish _ _ q44 :)
                                                                          exact Classical.byContradiction q45))).mpr
  rw [AlmostEq, ←sub_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.G
   let q5 := q3.n
   let q6 := Slot.t (Params.notch q2 (lip s) (Slot.m (lip t) q5)) - Slot.t (lip t)
   let q7 := HB.ell (Slot.I (lip t))
   let q8 := q6 * q7
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   let q12 : (Hy ℝ) := hnatCast q3.T
   let q13 := ScaleSeq.Q 700000000
   let q14 := Scale.v q3.h
   let q15 : (Tropic.Basis q10) := { base := 43, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => 1 / hnatCast q5) fun h => Tropic.Op.inv q10 (hnatCast q5)) (Tropic.fork q10 2 (fun h =>
                                       Tropic.Op.sub q10 q6 (1 / hnatCast q5)) fun h => q6)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Tropic.Step.cost q10 q4) fun h => q11) (Tropic.fork q10 6 (fun h => q12 ^ 4) fun h =>
                                       hnatCast q5))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q4) fun h => q7) (Tropic.fork q10 10 (fun h => q8) fun h => q12)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h =>
     q13) fun h => Tropic.Op.sub q10 q12 q13) (Tropic.fork q10 14 (fun h => Tropic.Op.sub q10 q11 q7) (Tropic.fork q10 15 (fun h => Tropic.Step.cost q10 q14) fun h => q14)))) }
   have q16 := Tropic.spot_intro q10 q15 0 (1 / hnatCast q5) 43 rfl rfl
   have q17 := Tropic.spot_intro q10 q15 1 (Tropic.Op.inv q10 (hnatCast q5)) 43 rfl rfl
   have q18 := Tropic.Op.scaleMul _ _ _ (1 / hnatCast q5) _ _ (@Tropic.Op.divRow q10 q11 _) (Tropic.Op.oneRow q10)
   have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 2 _ 43 rfl rfl) _ _ q16 q6 _ (@Tropic.spot_intro q10 q15 3 q6 43 rfl rfl) (@Tropic.Op.subRow q10 q6 _))
   let q22 := Tropic.Step.two q10
   have q23 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q24 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q4 q11) (@Iff.refl _) (And.right (And.right q23))
   let q25 := Scale.v q3.r
   have q26 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q27 := Tropic.Step.cmp_link q10 q25 q25 q11 (@And.left _ _ q23) (Tropic.Step.cmp_z _ _ _ _ q26)
   let q30 := Scale.v q3.sharp
   have q31 := @Iff.mp _ (¬Tropic.Cmp q10 q30 q12 q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
   have q33 := fun (q29 : (Tropic.Good q10 false false (q12 ^ 4) :)) => have q32 := (@Iff.mp (Tropic.Good q10 false false (q12 ^ 4) :) (Tropic.Good q10 false false q12) (@Tropic.Step.pow_zero_link q10 q12 _ 3 rfl) q29 :);
     (Tropic.Step.cmp_z _ _ _ _ q31 q32 :)
   have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl)
   have q35 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q34) 5
   have q36 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q34)
   have q48 := @Iff.mp _ (¬Tropic.Cmp q10 q30 (hnatCast q5) (q12 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
   have q49 := Tropic.Mag.ofInv _ _ _ _ (@Tropic.spot_intro q10 q15 7 _ 43 rfl rfl) _ _ q17 rfl (Tropic.Step.cmp_z _ _ _ _ q48)
   have q50 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q49)
   have q51 := Tropic.Mag.ofUnit _ _ q30 _ (@Tropic.Mag.negUnit q10 q15 _ (@Tropic.Mag.ofPow q10 q15 q12 _ (@Tropic.spot_intro q10 q15 11 q12 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 6 _ 43 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q10 q30 q12 q11 q31)))
   have q52 := Tropic.Mag.strong _ _ q30 _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 12 q13 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))) q27
   have q53 := Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.times _ _ _ _ q52 4)
   have q55 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 13 _ 43 rfl rfl) q13 _ (Tropic.spot_intro q10 q15 12 q13 43 rfl rfl) q12 _
     (Tropic.spot_intro q10 q15 11 q12 43 rfl rfl) (@Tropic.Op.subRow q10 q12 q13)))
   have q57 := Tropic.spot_intro q10 q15 13 (Tropic.Op.sub q10 q12 q13) 43 rfl rfl
   have q58 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q12 q13) (@ScaleSeq.QN_cast _))
   have q61 := fun (q54 : ¬Tropic.Cmp q10 q22 q13 q12) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q15 11 q12 43 rfl rfl) q54 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 11))) q56 (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q57 q58) :);
     (Tropic.Lin.finish q10 q15 true q13 true (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro q10 q15 12 q13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13))
        (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.spot (Nat.pow 43 13))))
        (Tropic.Lin.plus _ _ _ _ _ q55 _ q59) 0 (@Tropic.checked q10 q15 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q13) (@And.left _ _ (@ScaleSeq.Q_large _))) :)
   have q62 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q63 := @Iff.mp _ (¬Tropic.Cmp q10 (ScaleSeq.Q 510000001) q13 q11) (@Iff.refl _) (ScaleSeq.Q_gap q62)
   have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 12 q13 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 11 q12 43 rfl rfl) (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q10 q30)
   have q68 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 14 _ 43 rfl rfl) q7 _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) q11 _
     (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) (@Tropic.Op.subRow q10 q11 q7)))
   have q72 := fun (q70 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q11 q7)) => @Iff.mp (q7 < 1) _ (Tropic.Op.ltNot q10 q7 q11) (Slot.ell_lt (lip t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q11 q7) (@Tropic.Step.sign_cover q10 _ q70))
   have q73 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q10 q15 14 _ 43 rfl rfl) (Classical.byContradiction q72)
   have q76 := fun (q67 : ¬Tropic.Cmp q10 q22 q7 q11) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) q67 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 5))) q69 (Tropic.Pack.spot (Nat.pow 43 14)) q73 :); (Tropic.Lin.finish q10 q15 true q7 true (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q74) 0 (@Tropic.checked q10 q15 _ 43 rfl rfl)
                                                                        (@Iff.mp _ _ (@Tropic.Op.ltNot q10 _ q7) (@HB.ell_pos _)) :)
   have q79 := fun (q77 : Tropic.Good q10 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q10 true true q7) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q7) (HB.ell_pos (Slot.I (lip t))) (Tropic.Step.of_zero q10 q7 true q77)
   have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) (Classical.byContradiction q76) q79 (Tropic.Mag.twoMark q10 q14)
   have q82 := fun (q65 : Tropic.Cmp q10 q22 q4 q7) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) q65 (Tropic.Step.cmp_z _ _ _ _ q24)
     (Tropic.Mag.twoMark q10 q14) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) q24 q27 _ (Tropic.Mag.plus _ _ _ _ q66 _ q80)
     (@Tropic.checked q10 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :)
   have q83 := Tropic.Mag.strong _ _ q30 _ _ _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) q82 q79
   have q92 := Tropic.spot_intro q10 q15 4 (Tropic.Step.cost q10 q4) 43 rfl rfl
   have q93 := Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_lb q10 q4) (Tropic.Step.cmp_z _ _ _ _ q24)
   let q94 := Tropic.Mag.join q10 q14 q30
   have q96 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q94)
   have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q24) q96
   have q107 := @Iff.mp _ (¬Tropic.Cmp q10 q25 q14 q11) (@Iff.refl _) (@And.left _ _ (And.right q23))
   have q108 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q15 16 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 15 _ 43 rfl rfl) (Tropic.Step.cost_lb q10 q14) (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q10 q94)
   have q109 := Tropic.Mag.ofUnit _ _ q94 _ (@Tropic.Mag.negUnit q10 q15 _ (@Tropic.Mag.ofPow q10 q15 q12 _ (Tropic.spot_intro q10 q15 11 q12 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 6 _ 43 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q10 q30 q12 q11 q31)))
   have q110 := Tropic.Mag.strong _ _ q94 _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 12 q13 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))) q27
   have q111 := Tropic.Mag.plus _ _ _ _ q109 _ (Tropic.Mag.times _ _ _ _ q110 4)
   have q114 := fun (q112 : Tropic.Cmp q10 q22 q14 q7) => have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 16 q14 43 rfl rfl) q107 q27 _
     (@Tropic.Mag.plus q10 q15 q25 _ (@Tropic.Mag.weak q10 q15 q25 q22 q7 _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) q11 _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) (Classical.byContradiction q76) q79 (@Tropic.Mag.twoMark q10 q25)) _
     (@Tropic.Mag.weak q10 q15 q25 q22 q14 _ (Tropic.spot_intro q10 q15 16 q14 43 rfl rfl) q7 _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q107) (@Tropic.Mag.twoMark q10 q25)))
     (@Tropic.checked q10 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
   have q115 := Tropic.Mag.strong _ _ q94 _ _ _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 16 q14 43 rfl rfl) q114 q79
   have q122 := Tropic.spot_intro q10 q15 2 (Tropic.Op.sub q10 q6 (1 / hnatCast q5)) 43 rfl rfl
   have q123 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q6 (1 / hnatCast q5))) (@Tropic.Op.leSub q10 q6 _) (@And.right _ _ c)
   have q130 := Tropic.checked q10 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 43 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) 1))) 43 rfl rfl
   have q132 := fun (q1 : ¬Much q4 q8 1) => have q41 := (fun (q40 : ¬Tropic.Cmp q10 q4 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q27 :);
     have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q15 3 q6 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 9 q7 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 10 q8 43 rfl rfl) rfl q42 :);
     have q45 := (Tropic.Mag.ofUnit _ _ q30 _ q43 :); have q86 := (fun (q84 : Tropic.Good q10 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q27 (Tropic.Step.prod_left q10 q6 q7 q8 rfl q84) :);
     have q121 := (fun (q21 : Tropic.Cmp q10 q22 q6 (Tropic.Op.inv q10 (hnatCast q5))) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 3 q6 43 rfl rfl) _ _ q17 q21 q86 (Tropic.Mag.twoMark q10 q30) :);
     have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q64 4) _ (Tropic.Mag.plus _ _ _ _ q83 _ q87) :); have q89 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q53) _ q88 :); have q91 := (fun
     (q28 : Tropic.Cmp q10 q22 (Tropic.Step.cost q10 q4) q11) => have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q10 q15 q30 q22 _ _ (@Tropic.spot_intro q10 q15 4 _ 43 rfl rfl) q11 _
     (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) q28 (@Tropic.Step.cmp_link q10 q22 q4 _ (@Tropic.Step.cost_lb q10 q4) (@Tropic.Step.cmp_z q10 q14 q4 q11 q24)) (@Tropic.Mag.twoMark q10 q30)) :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q10 q15 4 _ 43 rfl rfl) _ q37 (@Tropic.checked q10 q15 _ 43 rfl rfl) :); have q39 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q15 4 _ 43 rfl rfl) q38 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _ (Tropic.spot_intro q10 q15 10 q8 43 rfl rfl) (Classical.byContradiction q41) q27 q38 :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q15 q30 q22 q4 _
     (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 4 _ 43 rfl rfl) (@Tropic.Step.cost_lb q10 q4) (@Tropic.Step.cmp_z q10 q14 q4 q11 q24) (@Tropic.Mag.twoMark q10 q30)) _ (Tropic.Mag.plus _ _ _ _ q45 _ q44) :);
     have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) _ q46 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 6 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 7 _ 43 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q33 _ (Tropic.Mag.plus _ _ _ _ q47 _ q89) (@Tropic.checked q10 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q95 := (Tropic.Mag.weak _ _ _ q22 _ _ q92 _ _
     (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) (Tropic.Step.cost_ub _ _ q91) q93 (Tropic.Mag.twoMark q10 q94) :); have q98 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q15 _ _ (@Tropic.Mag.negUnit q10 q15 _
     (@Tropic.Mag.ofOne q10 q15 _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q95 _ q97) :); have q99 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q15 4 _ 43 rfl rfl) _ q98
     (@Tropic.checked q10 q15 _ 43 rfl rfl) :); have q100 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q15 4 _ 43 rfl rfl) q99 :); have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.weak q10 q15 q94 q22 q4 _
     (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) _ _ q92 (Tropic.Step.cost_lb q10 q4) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q10 q94)) :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q15 _ _
     (@Tropic.Mag.ofOne q10 q15 _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl))) _ q101 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q10 q15 8 q4 43 rfl rfl) q24 q27 _ q102 (@Tropic.checked q10 q15 _ 43 rfl rfl) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q15 5 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q10 q15 10 q8 43 rfl rfl) (Classical.byContradiction q41) q27 q99 :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q10 q15 q94 _ (@Tropic.Mag.ofUnit q10 q15 q94 _ (Tropic.Mag.negUnit _ _ _ q49)) _
     (@Tropic.Mag.marked q10 q15 q94 q14 _ (@Tropic.spot_intro q10 q15 15 _ 43 rfl rfl) (@Tropic.Mag.leftMark q10 q94 q14 q30 (Tropic.Mag.rootMark q10 q94)))) :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q15 q94 _
     (@Tropic.Mag.times q10 q15 q94 _ (@Tropic.Mag.ofUnit q10 q15 q94 _ q34) 5) _ (@Tropic.Mag.ofUnit q10 q15 q94 _ q43)) _ q105 :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.weak q10 q15 q94 q22 q6 _
     (Tropic.spot_intro q10 q15 3 q6 43 rfl rfl) _ _ q17 q21 q86 (Tropic.Mag.twoMark q10 q94)) :); have q117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q15 q94 _ (@Tropic.Mag.weak q10 q15 q94 q22 q13 _
     (Tropic.spot_intro q10 q15 12 q13 43 rfl rfl) q12 _ (Tropic.spot_intro q10 q15 11 q12 43 rfl rfl) (Classical.byContradiction q61) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q10 q94)) 4) _ q116 :);
     have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q111) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 6 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 7 _ 43 rfl rfl) q48 q33 _
     (Tropic.Mag.plus _ _ _ _ q106 _ q118) (@Tropic.checked q10 q15 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q119) :) :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q122 q123) :); have q125 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q6 _ q20) _ q124 :); have q129 := (fun (q126 : Tropic.Good q10 true true q6) => have q127 := (Tropic.Step.sign_zero q10 q6 (@And.left _ _ c) q126 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q27 (Tropic.Step.prod_left q10 q6 q7 q8 rfl q127) :) :);
     (Tropic.Lin.finish q10 q15 true q6 true (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q10 q15 3 q6 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 43 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) q125 0 q130 q129 :)
   exact Classical.byContradiction q132)

theorem clip_thin (h : t.Thin s) :
    u.clip s ((lip t).m u.z.n) = (u.z.res (lip s) (lip t)).ker := by
  obtain ⟨j,e⟩ := u.clip_data h
  apply HX.Obj.Sub.eq_of_le_of_dim_ge (u.ker_le s (u.z.notch_le ..) j)
  rw [u.ker_width s (j.trans (u.z.notch_le ..)), u.ker_width s (u.z.notch_le ..), e]

theorem clip_maps (a : ℕˢ) {T : u.d.Bop} (h : T.Rat) :
    (u.playX (lip s) T).image (u.clip s a) ≤ u.clip s a := by
  refine Hom.image_le.mpr (fun _ x hx => Hom.mem_preimage.mpr ?_)
  rw [clip,Hom.mem_ker,←Hom.comp_apply,u.playX_res (u.lip_live _) (u.z.notch_le ..) h,
    Hom.comp_apply, Hom.mem_ker.mp hx]
  simp

end OAI.NumberTheory.ShaFiniteness.Init.Play
