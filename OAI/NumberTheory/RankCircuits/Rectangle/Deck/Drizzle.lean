-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Fog

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

open Classical

lemma fog_sum (I : Band) (f : A.g.Tile → ℝ) :
    A.measure.eval (fun c => if A.Fog I.a I.b c then f c.i else 0) =
      ∑ i ∈ A.g.active I, ((A.g.cell i).b * (A.g.cell i).mu) * f i := by
  simp only [A.fog_band]
  rw [A.measure_vary (fun i => if i ∈ A.g.active I then f i else 0)]
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

lemma fog_bounds {I} (sm : Slim p I) :
    let M := A.measure.eval (fun c => if A.Fog I.a I.b c then 1 else 0)
    I.ell ≤ M + 2*A.g.err ∧ M ≤ I.ell + A.g.err * I.ell := by
  rw [A.fog_sum _ (fun _ => 1)]
  simp only [mul_one]
  have h := A.g.clip_ell sm
  refine ⟨(sub_le_iff_le_add'.mp h.2).trans (add_le_add
    (Finset.sum_le_sum fun _ _ => A.g.cell_upper _)
    (mul_le_mul_of_nonneg_left A.g.δ_err (by norm_num))), ?_⟩
  refine (Finset.sum_le_sum (s := A.g.active I) (fun _ _ => A.g.cell_over _)).trans ?_
  rw [← Finset.mul_sum,← one_add_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h.1)
    (add_nonneg zero_le_one A.g.err_pos.le)

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {x y : ℝˢ}

omit [PrismAPI] in
lemma mod_fog (hp : z.Has p) (hx : 0 < x) (l : x ≤ y) (u : y ≤ x*p.num) :
    z.G.Mod (hlog (y/x)) := by
  obtain ⟨a,b⟩ : 0 ≤ hlog (y/x) ∧ hlog (y/x) ≤ p.log := by
    (suffices q0 : ∀ {x : ℝ}, 0 < x → ∀ {y : ℝ}, x ≤ y → ∀ {p : Nat.Primes}, y ≤ x * Nat.cast p.val → 0 ≤ Real.log (y / x) ∧ Real.log (y / x) ≤ Real.log (Nat.cast p.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q20 := @instMulHy._proof_1 ℝ Real.instMul x (HPrime.num p)
        have q22 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q32 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv y x
        have q57 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q55 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q54 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q52 := (fun
          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage y q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :);
          have q51 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q15.run i)) ≤ q10 (q15.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ y _ (fun i => q10 (q15.run i))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx q3 q8) q15) :); have q49 := (fun (q17 : ShelfModel.Sample → Nat.Primes) (q18 : Rep q15.stage p q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q17
          (@Transfer.Prog.models_empty q15.stage) q18 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i =>
          (q17 i).val) (@Transfer.Prog.models_empty q15.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.num p) _ (fun i => Nat.cast (q17 i).val) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (x * HPrime.num p) _ (fun i => q2 (q8.run (q15.run i)) * Nat.cast (q17 i).val) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q26) :);
          have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q48 := (fun (q29 : Reidx q15.stage) (q30 : ∀ (i : ShelfModel.Sample), q10 (q15.run (q29.run i)) ≤ q2 (q8.run (q15.run (q29.run i))) * Nat.cast (q17
          (q29.run i)).val) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage ℝ 0) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ q32 _
          (@Transfer.Prog.models_push _ _ _ q4 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ y _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ y _ (Rep.reidx q11 q15) q29)) (@Rep.reidx _ q4 _ x _ (Rep.reidx
          (Rep.reidx q3 q8) q15) q29)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (y / x) _ (fun i => q10 (q15.run (q29.run i)) / q2 (q8.run (q15.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q33 :);
          have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (y / x)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (y / x)) _ (fun i => Real.log (q10 (q15.run (q29.run i)) / q2 (q8.run (q15.run
          (q29.run i))))) q31 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q17 (q29.run i)).val)
          (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q29.stage)
          (@Rep.reidx _ _ _ p q17 q18 q29))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.num p) _ (fun i => Nat.cast (q17 (q29.run i)).val) (@Transfer.Prog.models_empty q29.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (y / x)) _ (fun i => Real.log
          (q10 (q15.run (q29.run i)) / q2 (q8.run (q15.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q35 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q17
          (q29.run i)).val)) q41 q40 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => q0 (q9 (q15.run (q29.run q44))) (q16 (q29.run q44)) (q30 q44) :);
          have q47 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q37 q43) q46 :); (Transfer.doneBase q29.stage _ q47 :) :); (Transfer.dischargeProof _ _ _ u _ q28 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q15.stage Type Nat.Primes) q49 :) :); (Transfer.dischargeProof _ _ _ l _ q14 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q52 :) :);
          (Transfer.dischargeProof _ _ _ hx _ q7 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q55 :)
        exact Transfer.doneClose _ _ q57); clear p x y mod_fog hp hx l u; intro x hx y l p u)
    have g := (one_le_div hx).mpr l
    exact ⟨Real.log_nonneg g,Real.log_le_log (zero_lt_one.trans_le g)
      ((div_le_iff₀ hx).mpr (by rwa [mul_comm]))⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := hlog (y / x)
   have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q11 := Scale.v q2.G
   have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 2 (HPrime.log p) 7 rfl rfl
   have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 8 (Tropic.Op.sub q6 q3
     (HPrime.log p)) 7 rfl rfl
   have q14 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (HPrime.log p))) (Tropic.Op.leSub q6 q3 (HPrime.log p)) b
   let q23 := Tropic.Step.two q6
   have q25 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q11 (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h))
   have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
   have q27 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 0 q7 7 rfl rfl
   have q30 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 1 q3 7 rfl rfl
   have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h =>
     Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
   have q35 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 4 (Scale.v q2.h) 7 rfl rfl
   have q36 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 5 (Tropic.Step.cost q6
     (Scale.v q2.h)) 7 rfl rfl
   have q37 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q11 (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h))
   have q38 := Tropic.Mag.weak _ _ _ q23 _ _ q35 _ _ q36 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q34) q37
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q25)) _ q38
   have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ q39
   have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q40 (@Tropic.checked q6 _ _ 7 rfl rfl)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q11 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
   have q43 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 6 q11 7 rfl rfl
   have q44 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4
     (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) 7
     (Tropic.Step.cost q6 q11) 7 rfl rfl
   have q45 := Tropic.Mag.weak _ _ _ q23 _ _ q43 _ _ q44 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q42) q37
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q11 _ (@Tropic.spot_intro q6 _ 7 _ 7 rfl rfl) (@Tropic.Mag.leftMark q6 _ q11 _ q26)) _ q45
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ q46
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 6 q11 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q47 (@Tropic.checked q6 _ _ 7 rfl rfl)
   have q50 := fun (q1 : ¬Scale.Mod q2.G q3) => have q19 := (fun (q17 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z q6 q11 q3 q7 q1 (Tropic.Step.sign_zero q6 q3 a q17) :); have q21 := (fun (q10 : ¬Tropic.Promo q6 true q3
     (HPrime.log p)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8)))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 8 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) q3 _
     (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q15 :); (Tropic.Lin.finish q6
     ({ base := 7, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => HPrime.log p) fun h => q2.bar)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h =>
     Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q11) fun h => Tropic.Op.sub q6 q3 (HPrime.log p)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))))) q16 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q21) :); have q24 := (Tropic.Step.cmp_link _ q23 _ _ q22 (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q27 (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) q24
     (Tropic.Mag.rightMark _ _ _ _ q26) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q6 _ _ q23 q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ _ q12 q22 (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
     (@Tropic.Mag.twoMark q6 _)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q30 q1 q9 _ q29 q31 :); have q33 := (Tropic.Mag.joinOut _ _ _ _ q32 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q27 _ _
     (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q7 _ q27 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q25))) (@Tropic.checked q6 _ _ 7 rfl rfl)) :); have q49 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q41) q48 :); (Tropic.Mag.finish _ _ q49 :)
   exact Classical.byContradiction q50)

open Classical

def shade (f : z.Flag p) (c : z.Cell p) : ℝˢ := if c ∈ f then 1 else 0

lemma fog_measure (hp : z.Has p) (hx : 0 < x) (l : x ≤ y) (u : y ≤ x*p.num) :
    heval (z.cloud p) (z.shade (z.fog x y)) =ₐ[z.G.v] hlog (y/x) := by
  rcases l.eq_or_lt with rfl|e
  · rw [show (z.shade (z.fog (p := p) x x)) = fun _ => 0 by
          funext c; exact if_neg fun h => lt_irrefl x (z.fog_lt h),
        heval_zero,div_self hx.ne',show hlog 1 = 0 by (suffices q0 : Real.log 1 = 0 from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                          have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                          have q3 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 1) _ q2
                                                          have q4 := Transfer.tr_eq _ _ (hlog 1) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                                                          exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact Real.log_one]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toSettings
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q5 := Tropic.Op.subRow q4 (Tropic.Step.zero q4) (Tropic.Step.zero q4)
     have q6 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q4 }) 0 (0 - 0) 5 rfl rfl
     have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => 0 - 0) fun h => Tropic.Step.zero q4 }) 1 (Tropic.Step.zero q4) 5 rfl rfl
     have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q7 q5)
     let q10 := Tropic.Step.one q4
     have q12 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q14 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q10 (And.left q12) (Tropic.Step.cmp_z _ _ _ _ q13)
     have q17 := fun (q1 : ¬AlmostEq (Scale.v q2.G) 0 0) => have q11 := (fun (q9 : ¬Tropic.Cmp q4 (Scale.v q2.G) q10 (0 - 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :);
       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ (Tropic.Lin.ofZero _ _ false (0 - 0) _ q8) 0 (@Tropic.checked q4 _ _ 5 rfl rfl) q15 :)
     exact byContradiction q17)
  have bounds : let M := heval (z.cloud p) (z.shade (z.fog x y))
                hlog (y/x) ≤ M + 2*z.dust p ∧ M ≤ hlog (y/x) + z.dust p * hlog (y/x) := by
    (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
       (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ), ∀ (x17 : IsTotallyComplex fld.K), ∀ (x18 : Finite L), ∀ (x19 : Nonempty L), ∀ (maps : (p : Nat.Primes) → Atlas fld p n bar), ∀ {x21 : Nat.Primes}, ∀ {x22 : ℝ}, (0 < x22) → ∀ {x24 : ℝ}, (@LT.lt ℝ Real.partialOrder.toLT x22 x24) → x24 ≤ x22 * Nat.cast x21.val → let a₀ : Atlas fld x21 n bar := maps x21;
       let this : IsTotallyComplex fld.K := x17; let this : Finite L := x18; let this : Fintype L := Fintype.ofFinite L; let this : Nonempty L := x19; Real.log (x24 / x22) ≤ ((Atlas.measure (maps x21)).eval fun (x : Atlas.Chip
       (maps x21)) => if Atlas.Fog (maps x21) x22 x24 x then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) + Nat.cast (nat_lit 2) * Mesh.err (maps x21).g ∧ ((Atlas.measure (maps x21)).eval fun (x : Atlas.Chip (maps x21)) =>
       if Atlas.Fog (maps x21) x22 x24 x then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) ≤ Real.log (x24 / x22) + Mesh.err (maps x21).g * Real.log (x24 / x22) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := fixed StationField
        let q27 := fixed ℝ
        have q82 := @instMulHy._proof_1 ℝ Real.instMul x (HPrime.num p)
        have q84 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
        have q94 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv y x
        let q98 := hlog (y / x)
        let q100 := chip z p
        let q101 : (Obj.El (Flag z p)) := fog z x y
        let q102 := shade z q101
        let q103 := heval (cloud z p) q102
        have q104 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q105 := 2 * dust z p
        let q106 := opackOn (HFinset.pred (HMeasure.supp (cloud z p))) q102
        let q168 := dust z p * q98
        have q169 := @instMulHy._proof_1 ℝ Real.instMul (dust z p) q98
        have q225 := fun (q1 : ShelfModel.Stage) => have q223 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q221 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q219 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q217 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
          (q10.run i)) => have q215 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q213 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) =>
          have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q211 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q209 := (fun (q18 : Reidx q14.stage)
          (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage)
          (@Transfer.tr_std q18.stage ℕ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q21 :); have q207 := (fun (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q18) q23 :); have q205 := (fun
          (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q23.stage z.bar q25) => have q203 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25 (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx
          (Rep.reidx q30 q18) q23) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run i))))))))
          (@Transfer.Prog.models_empty q28.stage) q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q28 :); have q201 := (fun
          (q34 : Reidx q28.stage) (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q14.run (q18.run (q23.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _
          (fun ρ => Finite ρ.2) _ _ q37 :); have q199 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx
          (Rep.reidx q26 q28) q34) q39 :); have q197 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))) =>
          have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))))) (@Transfer.Prog.models_empty q41.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46
          (Rep.reidx q47 q41) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q196 := (fun (q50 : Reidx q41.stage)
          (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16 (q18.run (q23.run (q28.run (q34.run (q39.run
          (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run (q41.run (q50.run i))))))) (q52 : Rep q50.stage (maps z) q51) => have q57 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q194 := (fun (q53 : Reidx q50.stage) (q54 : ∀ (i : ShelfModel.Sample), q51 (q53.run i) = q51 (q53.run i)) => have q58 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run i))))))))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q57 q53) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run i))))))))) q58 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q45 q50) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run i))))))) q59 (@Rep.reidx _ q27 _ _ _
          (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q51 (q53.run i)) q60
          (@Rep.reidx _ _ _ _ q51 q52 q53) :); have q192 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q53.stage p q55) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q55 q61 q56 :);
          have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q63 q63 :); have q191 := (fun (q65 : Reidx q53.stage)
          (q66 : ∀ (i : ShelfModel.Sample), q51 (q53.run (q65.run i)) (q55 (q65.run i)) = q51 (q53.run (q65.run i)) (q55 (q65.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q65.stage) (@Transfer.tr_std q65.stage ℝ 0) :); have q189 := (fun (q67 : ShelfModel.Sample → ℝ) (q68 : Rep q65.stage x q67) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q27 _ x _ q67 q69 q68 :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q70 :); have q188 := (fun (q72 : Reidx q65.stage) (q73 : ∀ (i : ShelfModel.Sample), 0 < q67 (q72.run i)) =>
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q67 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q68 q72) :); have q110 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q45 q50) q53) q65) q72 :); have q112 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q53) q65) q72 :); have q186 := (fun
          (q74 : ShelfModel.Sample → ℝ) (q75 : Rep q72.stage y q74) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ q74 q76 q75 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q77 :);
          have q185 := (fun (q79 : Reidx q72.stage) (q80 : ∀ (i : ShelfModel.Sample), q67 (q72.run (q79.run i)) < q74 (q79.run i)) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ (fun i => q74 (q79.run i))
          (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q75 q79) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q67 (q72.run (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx
          (Rep.reidx q68 q72) q79) :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q65) q72) q79 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run (q72.run (q79.run i))))
          (@Transfer.Prog.models_empty q79.stage) q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q55
          (q65.run (q72.run (q79.run i)))).val) (@Transfer.Prog.models_empty q79.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (HPrime.num p) _ (fun i => Nat.cast (q55 (q65.run (q72.run (q79.run i)))).val) q83
          (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q88) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (x * HPrime.num p) _ (fun i => q67 (q72.run (q79.run i)) * Nat.cast (q55 (q65.run (q72.run (q79.run i)))).val) q81
          (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q89) :); have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q90 :); have q114 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ q51 q52 q53) q65) q72) q79 :); have q184 := (fun (q92 : Reidx q79.stage) (q93 : ∀ (i : ShelfModel.Sample), q74 (q79.run (q92.run i)) ≤ q67 (q72.run (q79.run (q92.run i))) * Nat.cast (q55 (q65.run (q72.run
          (q79.run (q92.run i))))).val) => have q95 := (Transfer.Prog.rep_read _ _ _ _ _ q94 _ (@Transfer.Prog.models_push _ _ _ q27 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q27 _ y _ _ (@Transfer.Prog.models_empty q92.stage)
          (@Rep.reidx _ q27 _ y _ (Rep.reidx q75 q79) q92)) (@Rep.reidx _ q27 _ x _ (Rep.reidx (Rep.reidx q68 q72) q79) q92)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (y / x) _ (fun i => q74 (q79.run
          (q92.run i)) / q67 (q72.run (q79.run (q92.run i)))) (@Transfer.Prog.models_empty q92.stage) q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (y / x)) _ q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q27 _ q98 _ (fun i => Real.log (q74 (q79.run (q92.run i)) / q67 (q72.run (q79.run (q92.run i))))) (@Transfer.Prog.models_empty q92.stage) q97 :); have q107 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (Rep.reidx q57 q53) q65) q72) q79) q92 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run
          (q39.run (q41.run (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run i))))))))))))))))) (@Transfer.Prog.models_empty q92.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
          q55 (q65.run (q72.run (q79.run (q92.run i))))) q108 (Rep.reidx q85 q92) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run
          (q53.run (q65.run (q72.run (q79.run (q92.run i))))))))))))) q109 (Rep.reidx (Rep.reidx q110 q79) q92) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run
          (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run i))))))))))) q111 (Rep.reidx (Rep.reidx q112 q79) q92) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
          (maps z) _ (fun i => q51 (q53.run (q65.run (q72.run (q79.run (q92.run i)))))) q113 (Rep.reidx q114 q92) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q115 :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q100 _ (fun i => Atlas.Chip (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))))
          (@Transfer.Prog.models_empty q92.stage) q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@cloud._proof_1 qi1 z p) _ q115 :); have q119 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
          FMeasure ρ.2) (HMeasure q100) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q100) (cloud z p) (fun i => ⟨PUnit.unit, Atlas.Chip (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i)))))
          (q55 (q65.run (q72.run (q79.run (q92.run i))))))⟩) (fun i => Atlas.measure (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i))))))) q117 q118 :); have q137 := (Rep.reidx (Rep.reidx
          (Rep.reidx q68 q72) q79) q92 :); have q150 := (fun (q120 : Obj.El q100) (q121 : Reidx q92.stage) (q122 : (i : ShelfModel.Sample) → Atlas.Chip (q51 (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))) (q55 (q65.run
          (q72.run (q79.run (q92.run (q121.run i)))))))) (q123 : Rep q121.stage q120 q122) => have q124 := (@ite_internal q27 (q120 ∈ q101) (propDecidable (q120 ∈ q101)) 1 0 :); have q125 := (@icond._proof_1 q27 (truthData
          (q120 ∈ q101)) 1 0 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) (@Transfer.Prog.models_empty q121.stage) (@Transfer.tr_std q121.stage Type ℝ) :);
          have q127 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run (q72.run (q79.run
          (q92.run (q121.run i)))))))))))))))))) (@Transfer.Prog.models_empty q121.stage) (@Rep.reidx _ q4 _ _ _ q107 q121) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run (q72.run
          (q79.run (q92.run (q121.run i)))))) q127 (Rep.reidx (Rep.reidx q85 q92) q121) :); have q129 := (Rep.reidx (Rep.reidx (Rep.reidx q110 q79) q92) q121 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))))))))))) q128 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _
          (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))))))))) q130 (@Rep.reidx _ q27 _ _ _ (Rep.reidx (Rep.reidx q112 q79) q92) q121) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q51 (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i))))))) q131 (@Rep.reidx _ _ _ _ _
          (Rep.reidx q114 q92) q121) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q100 _ (fun i =>
          Atlas.Chip (q51 (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))) (q55 (q65.run (q72.run (q79.run (q92.run (q121.run i)))))))) (@Transfer.Prog.models_empty q121.stage) q133 :);
          have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q134 (@Transfer.tr_std q121.stage Type Prop) :); have q136 := (Rep.reidx (Rep.reidx
          (Rep.reidx q75 q79) q92) q121 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q67 (q72.run (q79.run (q92.run (q121.run i))))) q132 (Rep.reidx q137 q121) :); have q139 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q27 _ y _ (fun i => q74 (q79.run (q92.run (q121.run i)))) q138 q136 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@fog._proof_1 qi1 z p x y) _ q139 :); have q141 := (@Transfer.Prog.models_push q121.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q100 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q100) (fixed Prop)) q101 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q51 (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))) (q55 (q65.run (q72.run (q79.run (q92.run
          (q121.run i)))))))⟩, Prop⟩) (fun i => Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))) (q55 (q65.run (q72.run (q79.run (q92.run (q121.run i))))))) (q67 (q72.run (q79.run (q92.run (q121.run i))))) (q74
          (q79.run (q92.run (q121.run i))))) q135 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q100 _ q120 _ q122 q141 q123 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q100
          (fixed Prop) q101 q120) _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q101 q120) _ (fun i => Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run (q92.run (q121.run i)))))) (q55 (q65.run
          (q72.run (q79.run (q92.run (q121.run i))))))) (q67 (q72.run (q79.run (q92.run (q121.run i))))) (q74 (q79.run (q92.run (q121.run i)))) (q122 i)) (@Transfer.Prog.models_empty q121.stage) q143 :);
          have q145 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q120 ∈ q101)) _ (fun i => Atlas.Fog (q51 (q53.run (q65.run (q72.run
          (q79.run (q92.run (q121.run i)))))) (q55 (q65.run (q72.run (q79.run (q92.run (q121.run i))))))) (q67 (q72.run (q79.run (q92.run (q121.run i))))) (q74 (q79.run (q92.run (q121.run i)))) (q122 i)) q126 (Transfer.rep_truthData
          (q120 ∈ q101) _ q145) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q27 _ 1 _ (fun i => 1) q146 (@Transfer.tr_std q121.stage ℝ 1) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ 0 _
          (fun i => 0) q147 (@Transfer.tr_std q121.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q124 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q148) :) :); have q151 := (opackOn_rep q100 _ q102 _ _ (fun i x => if Atlas.Fog (q51 (q53.run
          (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))) (q67 (q72.run (q79.run (q92.run i)))) (q74 (q79.run (q92.run i))) x then 1 else 0) q116 (@Transfer.tr_std q92.stage Type ℝ) q150
          (HFinset.pred (HMeasure.supp (cloud z p))) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q100 q27) _ q106 _ (fun i x => if Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run
          (q72.run (q79.run (q92.run i)))))) (q67 (q72.run (q79.run (q92.run i)))) (q74 (q79.run (q92.run i))) x then 1 else 0) q119 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q100
          (cloud z p) q106) _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q103 _ (fun i => (Atlas.measure (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run
          (q92.run i))))))).eval fun x => if Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))) (q67 (q72.run (q79.run (q92.run i)))) (q74 (q79.run
          (q92.run i))) x then 1 else 0) (@Transfer.Prog.models_empty q92.stage) q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q92.stage)
          (@Transfer.tr_std q92.stage ℝ (Nat.cast 2)) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run (q72.run (q79.run (q92.run i))))) (@Transfer.Prog.models_empty q92.stage)
          (Rep.reidx q85 q92) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run
          (q72.run (q79.run (q92.run i))))))))))))))))) q156 q107 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run (q65.run
          (q72.run (q79.run (q92.run i))))))))))))) q157 (Rep.reidx (Rep.reidx q110 q79) q92) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q53.run
          (q65.run (q72.run (q79.run (q92.run i))))))))))) q158 (Rep.reidx (Rep.reidx q112 q79) q92) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i =>
          q51 (q53.run (q65.run (q72.run (q79.run (q92.run i)))))) q159 (Rep.reidx q114 q92) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@dust._proof_1 qi1 z p) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _
          (dust z p) _ (fun i => Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))).g) q155 q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul 2 (dust z p)) _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q105 _ (fun i => Nat.cast 2 * Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55
          (q65.run (q72.run (q79.run (q92.run i)))))).g) q154 q163 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q103 q105) _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _
          (q103 + q105) _ (fun i => ((Atlas.measure (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i))))))).eval fun x => if Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run
          (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))) (q67 (q72.run (q79.run (q92.run i)))) (q74 (q79.run (q92.run i))) x then 1 else 0) + Nat.cast 2 * Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i)))))
          (q55 (q65.run (q72.run (q79.run (q92.run i)))))).g) q99 q165 :); have q167 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q166 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ q169 _
          (@Transfer.Prog.models_push _ _ _ q27 _ q98 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q27 _ _ _ _ (@Transfer.Prog.models_empty q92.stage) q161) q97) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ q168 _
          (fun i => Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))).g * Real.log (q74 (q79.run (q92.run i)) / q67 (q72.run (q79.run (q92.run i))))) q99 q170 :);
          have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q98 q168) _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (q98 + q168) _ (fun i => Real.log (q74 (q79.run
          (q92.run i)) / q67 (q72.run (q79.run (q92.run i)))) + Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run (q92.run i))))) (q55 (q65.run (q72.run (q79.run (q92.run i)))))).g * Real.log (q74 (q79.run (q92.run i)) / q67 (q72.run
          (q79.run (q92.run i))))) q154 q172 :); have q174 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q173 :);
          have q182 : (∀ (q175 : ShelfModel.Sample), let a₀ := q51 (q53.run (q65.run (q72.run (q79.run (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175))))); let this := q35 (q39.run (q41.run (q50.run (q53.run (q65.run
            (q72.run (q79.run (q92.run q175)))))))); let this := q40 (q41.run (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run q175))))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run
            (q41.run (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run q175)))))))))))))); let this := q42 (q50.run (q53.run (q65.run (q72.run (q79.run (q92.run q175)))))); Real.log (q74 (q79.run (q92.run q175)) / q67 (q72.run (q79.run
            (q92.run q175)))) ≤ ((Atlas.measure (q51 (q53.run (q65.run (q72.run (q79.run (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175))))))).eval fun x => if Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run
            (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175)))))) (q67 (q72.run (q79.run (q92.run q175)))) (q74 (q79.run (q92.run q175))) x then 1 else 0) + Nat.cast 2 * Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run
            (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175)))))).g ∧ ((Atlas.measure (q51 (q53.run (q65.run (q72.run (q79.run (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175))))))).eval fun x =>
            if Atlas.Fog (q51 (q53.run (q65.run (q72.run (q79.run (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175)))))) (q67 (q72.run (q79.run (q92.run q175)))) (q74 (q79.run (q92.run q175))) x then 1 else 0) ≤ Real.log
            (q74 (q79.run (q92.run q175)) / q67 (q72.run (q79.run (q92.run q175)))) + Mesh.err (q51 (q53.run (q65.run (q72.run (q79.run (q92.run q175))))) (q55 (q65.run (q72.run (q79.run (q92.run q175)))))).g * Real.log (q74 (q79.run
            (q92.run q175)) / q67 (q72.run (q79.run (q92.run q175))))) := (fun (q175 : ShelfModel.Sample) => let q176 := (q53.run (q65.run (q72.run (q79.run (q92.run q175)))) :); let q177 := (q50.run q176 :); let q178 := (q41.run q177 :);
          let q179 := (q39.run q178 :); let q180 := (q28.run (q34.run q179) :); (q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q180))))) _ _ (q24 q180) (q25 q180) (q35 q179) (q40 q178) (q42 q177) (q51 q176) (q73 (q79.run (q92.run q175)))
          (q80 (q92.run q175)) (q93 q175) :) :); have q183 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q167 q174) q182 :); (Transfer.doneBase q92.stage _ q183 :) :); (Transfer.dischargeProof _ _ _ u _ q91 q184 :) :);
          (Transfer.dischargeProof _ _ _ e _ q78 q185 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℝ) q186 :) :); (Transfer.dischargeProof _ _ _ hx _ q71 q188 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q65.stage Type ℝ) q189 :) :); (Transfer.dischargeProof _ _ _ rfl _ q64 q191 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type Nat.Primes) q192 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (@Transfer.tr_eq _ _ _ _ _ q51 q51 q52 q52) q194 :) :); (Transfer.discharge _ _ (atlases z) _ _ q49 q196 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _
          (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q197 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q38) q199 :) :); (Transfer.dischargeProof _ _ _
          (Ambient.complex z.toAmbient) _ q33 q201 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q203 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q205 :) :);
          (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q207 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q209 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q14.stage Type ℕ) q211 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q213 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q215 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q217 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q219 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q221 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q223 :)
        exact Transfer.doneClose _ _ q225); clear p x y fog_measure hp hx l u e; intro fld kit L n hn bar _ _ _ maps p x hx y e u a₀ _ _ _ _)
    exact a₀.fog_bounds (I := ⟨x,y,hx,e⟩) (u.trans (mul_comm ..).le)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   let q4 := heval (cloud z p) (shade z (fog z x y))
   let q5 := hlog (y / x)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := q4 - q5
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := dust z p
   let q11 := Tropic.Op.sub q7 q5 (q4 + 2 * q10)
   let q12 := Tropic.Step.one q7
   let q13 : (Hy ℝ) := hnatCast q2.n
   let q14 := q13⁻¹
   let q15 : (Tropic.Basis q7) := { base := 37, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q5) (Tropic.fork q7 2 (fun h => q4) (Tropic.fork q7 3 (fun h => 2 * q10) fun h => q10)))
                                      (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q4 + 2 * q10) fun h => q11) (Tropic.fork q7 7 (fun h => Tropic.Step.cost q7 q3) (Tropic.fork q7 8 (fun h => q12) fun h => q3)))) (Tropic.fork q7 14
     (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => hnatCast q2.T ^ 4) fun h => q13) (Tropic.fork q7 12 (fun h => q14) (Tropic.fork q7 13 (fun h => hnatCast q2.T) fun h => Tropic.Op.sub q7 q10 (hexp (-q13))))) (Tropic.fork q7 16
     (Tropic.fork q7 15 (fun h => hexp (-q13)) fun h => Tropic.Op.sub q7 (hexp (-q13)) q14) (Tropic.fork q7 17 (fun h => q10 * q5) (Tropic.fork q7 18 (fun h => q5 + q10 * q5) fun h => Tropic.Op.sub q7 q4 (q5 + q10 * q5))))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q8 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q5 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q4 37 rfl rfl) (Tropic.Op.subRow q7 q4 q5)
   have q17 := Tropic.Op.scaleMul q7 2 q10 (2 * q10) 1 2 rfl (Tropic.Op.castRow q7 2)
   have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q15 3 (2 * q10) 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) _ _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q4 _ (Tropic.spot_intro q7 q15 2 q4 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 (2 * q10) 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 5 _ 37 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q11 _ (@Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 5 _ 37 rfl rfl) q5 _
     (Tropic.spot_intro q7 q15 1 q5 37 rfl rfl) (@Tropic.Op.subRow q7 q5 _)))
   have q21 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
   let q23 := Tropic.Step.two q7
   let q25 := Scale.v q2.sharp
   have q26 := @Iff.mp _ (¬Tropic.Cmp q7 q25 (hnatCast q2.T) q12) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q28 := fun (q24 : (Tropic.Good q7 false false (hnatCast q2.T ^ 4) :)) => have q27 := (@Iff.mp (Tropic.Good q7 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q7 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q7 _ _ 3 rfl) q24 :); (Tropic.Step.cmp_z _ _ _ _ q26 q27 :)
   have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl)
   have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q29) 5
   have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q34 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q35 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q12 (And.left q33) (Tropic.Step.cmp_z _ _ _ _ q34)
   have q36 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q29)
   have q38 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q29)
   have q39 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q3 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q33))
   have q40 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q39)
   have q46 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q3 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q47 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))))) 37 rfl rfl
   have q49 := fun (q37 : Tropic.Cmp q7 q23 (Tropic.Step.cost q7 q3) q12) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 7 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl) q37 q40
     (Tropic.Mag.rootMark q7 q23) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q15 7 _ 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q38 _ q41) (@Tropic.checked q7 q15 _ 37 rfl rfl) :);
     have q43 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q15 7 _ 37 rfl rfl) q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q7 q15 q23 q23 q3 _ (Tropic.spot_intro q7 q15 9 q3 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 7 _ 37 rfl rfl) (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q7 q23)) :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q29) _ q44 :);
     have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 9 q3 37 rfl rfl) q46 q35 _ q45 q47 :); (Tropic.Mag.finish _ _ q48 :)
   have q50 := Tropic.Mag.weak _ _ _ q23 _ _ (@Tropic.spot_intro q7 q15 7 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 9 q3 37 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q40 (Tropic.Mag.twoMark q7 q25)
   have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 9 q3 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q7 q25)
   have q52 := Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51)
   have q53 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 q15 7 _ 37 rfl rfl) _ q52 (@Tropic.checked q7 q15 _ 37 rfl rfl)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q13 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q56 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q15 11 q13 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q55)
   have q57 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q56)
   have q59 := Tropic.Mag.ofUnit _ _ q25 _ (@Tropic.Mag.negUnit q7 q15 _ (@Tropic.Mag.ofPow q7 q15 _ _ (@Tropic.spot_intro q7 q15 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 10 _ 37 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q7 q25 _ q12 q26)))
   have q60 := Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.times q7 q15 q25 _ (@Tropic.Mag.strong q7 q15 q25 q25 q12 _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 13 _ 37 rfl rfl) q26 q35) 4)
   have q62 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 15 _ 37 rfl rfl) q10 _
     (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) (@Tropic.Op.subRow q7 q10 _)) _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 16 _ 37 rfl rfl) q14 _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 15 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ q14)))
   have q63 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q10 (hexp (-q13)))) (@Tropic.Op.leSub q7 q10 _) (@And.left _ _ (@And.right _ _ (@dust_fine qi1 z p)))
   have q64 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q15 14 _ 37 rfl rfl) q63
   have q65 := Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q64
   have q67 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (hexp (-q13)) q14)) (@Tropic.Op.leSub q7 _ q14) (@And.right _ _ (@And.right _ _ (@dust_fine qi1 z p)))
   have q68 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q15 16 _ 37 rfl rfl) q67
   have q71 := fun (q61 : ¬Tropic.Cmp q7 q23 q10 q14) => have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) q61 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 12))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) q68 :); (Tropic.Lin.finish q7 q15 true q10 true (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot
                                                                                            (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q65 _ q69) 0 (@Tropic.checked q7 q15 _ 37 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q10) (@And.left _ _
     (@dust_fine qi1 z p))) :)
   have q74 := fun (q72 : Tropic.Good q7 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q7 true true q10) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q10) (@And.left _ _ (@dust_fine qi1 z p)) (Tropic.Step.of_zero q7 q10 true q72)
   have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) (byContradiction q71) q74 (Tropic.Mag.twoMark q7 q25)
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ q18) _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.radd q7 q15 q4 _ (Tropic.spot_intro q7 q15 2 q4 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 (2 * q10) 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 5 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q15 q11 _ (Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 5 _ 37 rfl rfl) q5 _ (Tropic.spot_intro q7 q15 1 q5 37 rfl rfl)
     (@Tropic.Op.subRow q7 q5 _)))
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 15 _ 37 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl)
     (@Tropic.Op.subRow q7 q10 _)) 2) _ (@Tropic.Lin.rzTimes q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 16 _ 37 rfl rfl) q14 _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 15 _ 37 rfl rfl) (@Tropic.Op.subRow q7 _ q14)) 2)
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q15 _ (@Tropic.Lin.radd q7 q15 q5 _ (Tropic.spot_intro q7 q15 1 q5 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 17 _ 37 rfl rfl) _ _
     (@Tropic.spot_intro q7 q15 18 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 19 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 18 _ 37 rfl rfl) q4 _ (Tropic.spot_intro q7 q15 2 q4 37 rfl rfl)
     (@Tropic.Op.subRow q7 q4 _))) _ q87
   have q89 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q88)
   have q90 := Tropic.spot_intro q7 q15 17 (q10 * q5) 37 rfl rfl
   have q98 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q29) 4
   have q103 := Tropic.spot_intro q7 q15 19 (Tropic.Op.sub q7 q4 (q5 + q10 * q5)) 37 rfl rfl
   have q104 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (q5 + q10 * q5))) (@Tropic.Op.leSub q7 q4 _) (@And.right _ _ bounds)
   have q106 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) (@Tropic.Lin.ofGood q7 q15 _ q11 _ _ _ (@Tropic.spot_intro q7 q15 14 _ 37 rfl rfl) q63) 2
   have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (@Tropic.Lin.ofGood q7 q15 _ q11 _ _ _ (@Tropic.spot_intro q7 q15 16 _ 37 rfl rfl) q67) 2
   have q124 := fun (q1 : ¬AlmostEq q3 q4 q5) => have q32 := (fun (q31 : ¬Tropic.Cmp q7 q3 q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 0 q8 37 rfl rfl) (byContradiction q32) q35 q53 :); have q58 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q54 _ q57) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q32) q35 :);
     have q80 := (fun (q22 : Tropic.Cmp q7 q23 q8 q10) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q8 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) q22 q76 (Tropic.Mag.twoMark q7 q25) :);
     have q78 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q75 _ q77) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 10 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 11 q13 37 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q28 _ (Tropic.Mag.plus _ _ _ _ q58 _ q78) (@Tropic.checked q7 q15 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) q80 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 4)) q81 2 :); have q120 := (fun (q83 : Tropic.Cmp q7 q23 q8 q11) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q15 0 q8 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) q83 q76 (Tropic.Mag.twoMark q7 q25) :); have q102 := (fun (q91 : Tropic.Promo q7 true q11 (q10 * q5)) => have q95 := (fun
     (q92 : Tropic.Good q7 false false q5) => have q93 := (Tropic.Step.prod_right q7 q10 q5 (q10 * q5) rfl q92 :); (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q91) (Tropic.Step.cmp_link _ _ _ _ q83 q76) q93 :) :);
     have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q5 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q12 37 rfl rfl) (mod_fog _ hp hx l u) q95 q53 :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 q25 _
     (@Tropic.Mag.ofMul q7 q15 q10 _ (Tropic.spot_intro q7 q15 4 q10 37 rfl rfl) q5 _ (Tropic.spot_intro q7 q15 1 q5 37 rfl rfl) _ _ q90 rfl (@Tropic.Step.cmp_link q7 q23 q11 _ (Tropic.Step.promo_cmp _ _ _ _ q91)
     (Tropic.Step.cmp_link _ _ _ _ q83 q76)))) _ q57 :); have q99 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q54) _ (Tropic.Mag.plus _ _ _ _ q96 _ q97) :); have q100 := (Tropic.Mag.plus _ _ _ _ q60 _
     (@Tropic.Mag.plus q7 q15 q25 _ q75 _ (@Tropic.Mag.plus q7 q15 q25 _ q84 _ (@Tropic.Mag.weak q7 q15 q25 q23 q11 _ (Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) _ _ q90 (Tropic.Step.promo_cmp _ _ _ _ q91)
     (Tropic.Step.cmp_link _ _ _ _ q83 q76) (Tropic.Mag.twoMark q7 q25)))) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 10 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 11 q13 37 rfl rfl) q55 q28 _
     (Tropic.Mag.plus _ _ _ _ q99 _ q100) (@Tropic.checked q7 q15 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q90 q102) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q103 q104) :); have q114 := (fun (q112 : Tropic.Good q7 true false q11) =>
     have q113 := (Tropic.Step.sign_zero _ _ q112 (@Iff.mp _ _ (@Tropic.Op.leSub q7 q5 _) (@And.left _ _ bounds)) :); (Tropic.Step.cmp_link _ _ _ _ q83 q76 q113 :) :); have q116 := (fun (q85 : ¬Tropic.Cmp q7 q23 q11 q14) =>
     have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) q85 :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) q107 2 :);
     have q110 := (Tropic.Lin.plus _ _ _ _ _ q106 _ (Tropic.Lin.plus _ _ _ _ _ q108 _ q109) :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q89 _ q105) _ q110 :); (Tropic.Lin.finish q7 q15 true q11 false
     (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 37 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot
     (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 15)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 14))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) 2)))) q111 0
     (@Tropic.checked q7 q15 _ 37 rfl rfl) q114 :) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 12 q14 37 rfl rfl) (byContradiction q116)
     (Tropic.Step.cmp_link _ _ _ _ q83 q76) (Tropic.Mag.twoMark q7 q25) :); have q118 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q84 _ q117) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q15 10 _ 37 rfl rfl) _ _ (Tropic.spot_intro q7 q15 11 q13 37 rfl rfl) q55 q28 _ (Tropic.Mag.plus _ _ _ _ q58 _ q118) (@Tropic.checked q7 q15 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :);
     have q121 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 6 q11 37 rfl rfl) q120 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q82 (Tropic.Pack.spot (Nat.pow 37 6)) q121 :);
     (Tropic.Lin.finish q7 q15 false q8 true (Tropic.Pack.spot (Nat.pow 37 0)) (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 3)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 2) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q122) 0 (@Tropic.checked q7 q15 _ 37 rfl rfl) q76 :)
   exact byContradiction q124)

lemma integrate_shade {d : ℝˢ} (hp : z.Has p)
    (hx : 0 < x) (l : x ≤ y) (u : y ≤ x*p.num) (md : z.G.Mod d)
    (f : z.Cell p → ℝˢ) (hf : Native f)
    (on : ∀ c ∈ z.fog x y, f c =ₐ[z.G.v] d)
    (off : ∀ c ∉ z.fog x y, f c =ₐ[z.G.v] 0) :
    heval (z.cloud p) f =ₐ[z.G.v] d * hlog (y/x) := by
  have := z.mod_cloud hp
  refine (eval_aeqNative (s := z.G.v) (g := fun c => d * z.shade (z.fog x y) c)
    (z.cloud p) (z.G.mod_mass (z.cloud p)) hf (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {d x y : ℝ}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), (d * if Atlas.Fog
                                                     (capture_3 p) x y i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) = f' i from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      let q10 := fixed ℝ
                                                      let q31 := chip z p
                                                      let q49 : (Obj.El (Flag z p)) := fog z x y
                                                      have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q97 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q95 := (fun
                                                        (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q93 := (fun (q8 : ShelfModel.Sample → ℝ)
                                                        (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q91 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
                                                        (q15.run i)) (q8 (q15.run i))) => let q18 := (q15.stage :); fun (q17 : Rep q18 (maps z) q16) => have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                        (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q18) (Rep.reidx q3 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q25 (Rep.reidx q5 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q26
                                                        (Rep.reidx q7 q15) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q27 (Rep.reidx q9 q15) :); have q29 := (Transfer.Prog.models_push _
                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q28 q17 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                        (ρ.2 ρ.1.1.1.2)) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i))))
                                                        (@Transfer.Prog.models_empty q18) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q32 (@Transfer.tr_std q18 Type ℝ) :);
                                                        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q89 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q18 d q19) => have q87 := (fun
                                                        (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q18 x q21) => have q85 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q18 y q23) => have q79 := (fun (q35 : Obj.El (Arr q31 q10))
                                                        (q36 : Reidx q18) (q37 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q36.run i) (q4 (q15.run (q36.run i)))) → ℝ) (q38 : Rep q36.stage q35 q37) =>
                                                        have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx
                                                        (Rep.reidx q3 q15) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q36.run i))) q39 (Rep.reidx (Rep.reidx q5 q15) q36) :);
                                                        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q36.run i))) q40 (Rep.reidx (Rep.reidx q7 q15) q36) :);
                                                        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q36.run i))) q41 (Rep.reidx (Rep.reidx q9 q15) q36) :);
                                                        have q43 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q36.run i)) q42
                                                        (@Rep.reidx q18 _ _ _ q16 q17 q36) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q43 :); have q77 := (fun (q45 : Obj.El q31)
                                                        (q46 : Reidx q36.stage) (q47 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i)))))) (q48 : Rep q46.stage q45 q47) =>
                                                        have q50 := (@instMulHy._proof_1 ℝ Real.instMul d (shade z q49 q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ d _ (fun i => q19 (q36.run (q46.run i)))
                                                        (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q20 q36) q46) :); have q52 := (@ite_internal q10 (q45 ∈ q49) (propDecidable (q45 ∈ q49)) 1 0 :);
                                                        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) (@Transfer.Prog.models_empty q46.stage) (@Transfer.tr_std q46.stage Type ℝ) :);
                                                        have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q36.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage)
                                                        (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q36) q46) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q36.run (q46.run i)))) q54
                                                        (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q36) q46) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q36.run (q46.run i)))) q55
                                                        (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q36) q46) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q36.run (q46.run i)))) q56 (Rep.reidx
                                                        (Rep.reidx (Rep.reidx q9 q15) q36) q46) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16
                                                        (q36.run (q46.run i))) q57 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q18 _ _ _ q16 q17 q36) q46) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q58 :);
                                                        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i => Atlas.Chip (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i))))))
                                                        (@Transfer.Prog.models_empty q46.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q60
                                                        (@Transfer.tr_std q46.stage Type Prop) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ x _ (fun i => q21 (q36.run (q46.run i))) q58 (Rep.reidx
                                                        (Rep.reidx q22 q36) q46) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ y _ (fun i => q23 (q36.run (q46.run i))) q62 (Rep.reidx (Rep.reidx q24 q36) q46) :);
                                                        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@fog._proof_1 qi1 z p x y) _ q63 :); have q65 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                        ρ.1.2 → ρ.2) (Arr q31 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                        (GermKit.U.standard Type) Transfer.Prog.empty q31) (fixed Prop)) q49 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i)))))⟩, Prop⟩)
                                                        (fun i => Atlas.Fog (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i))))) (q21 (q36.run (q46.run i))) (q23 (q36.run (q46.run i)))) q61 q64 :);
                                                        have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ q45 _ q47 q65 q48 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q31
                                                        (fixed Prop) q49 q45) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q49 q45) _ (fun i => Atlas.Fog (q16 (q36.run (q46.run i)) (q4 (q15.run
                                                        (q36.run (q46.run i))))) (q21 (q36.run (q46.run i))) (q23 (q36.run (q46.run i))) (q47 i)) (@Transfer.Prog.models_empty q46.stage) q67 :); have q69 := (Transfer.Prog.tr_readProp _
                                                        (fun ρ => ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q45 ∈ q49)) _ (fun i => Atlas.Fog (q16 (q36.run (q46.run i)) (q4 (q15.run
                                                        (q36.run (q46.run i))))) (q21 (q36.run (q46.run i))) (q23 (q36.run (q46.run i))) (q47 i)) q53 (Transfer.rep_truthData (q45 ∈ q49) _ q69) :); have q71 := (Transfer.Prog.models_push _
                                                        (fun ρ => ρ.1.2) q10 _ 1 _ (fun i => 1) q70 (@Transfer.tr_std q46.stage ℝ 1) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ 0 _ (fun i => 0) q71
                                                        (@Transfer.tr_std q46.stage ℝ 0) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q10 (truthData (q45 ∈ q49)) 1 0) _ q72 :); have q74 := (Transfer.Prog.models_push _
                                                        (fun ρ => ℝ) q10 _ (shade z q49 q45) _ (fun i => if Atlas.Fog (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i))))) (q21 (q36.run (q46.run i))) (q23 (q36.run (q46.run i)))
                                                        (q47 i) then 1 else 0) q51 (Transfer.rep_rewrite _ _ _ q52 _ _ q73) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q31 q10 q35 q45) _
                                                        (@Transfer.Prog.models_push _ _ _ q31 _ q45 _ q47 (@Transfer.Prog.models_push _ _ _ _ _ q35 _ _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ q60 (@Transfer.tr_std q46.stage Type ℝ))
                                                        (@Rep.reidx _ _ _ q35 q37 q38 q46)) q48) :); (Transfer.tr_eq _ _ _ (ieval q35 q45) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q74) q75 :) :); (@Transfer.tr_all q36.stage q31 (fun i =>
                                                        Atlas.Chip (q16 (q36.run i) (q4 (q15.run (q36.run i))))) (fun i => d * shade z q49 i = ieval q35 i) (fun i i_1 => (q19 (q36.run i) * if Atlas.Fog (q16 (q36.run i) (q4 (q15.run
                                                        (q36.run i)))) (q21 (q36.run i)) (q23 (q36.run i)) i_1 then 1 else 0) = q37 i i_1) q44 q77 :) :); have q80 := (@Transfer.tr_ex q18 (Arr q31 q10) (fun i => Atlas.Chip (q16 i (q4
                                                        (q15.run i))) → ℝ) (fun f' => ∀ (i : Obj.El q31), d * shade z q49 i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q16 i (q4 (q15.run i)))), (q19 i * if Atlas.Fog (q16 i (q4
                                                        (q15.run i))) (q21 i) (q23 i) i_1 then 1 else 0) = f' i_1) q34 q79 :); have q83 := (fun (q81 : ShelfModel.Sample) => @q0 (q2 (q15.run q81)) (q4 (q15.run q81)) (q6 (q15.run q81)) (q8
                                                        (q15.run q81)) (q16 q81) (q19 q81) (q21 q81) (q23 q81) :); have q84 := (Transfer.finish (Native fun c => d * shade z q49 c) _ q80 q83 :); (Transfer.doneBase q18 _ q84 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q87 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q89 :) :); (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge
                                                        (Transfer.charge ShelfModel.Stage.first q10 y) q10 x) q10 d) (Native fun c => d * shade z q49 c) (atlases z) (maps z) (fun i => (p : Nat.Primes) → Atlas (q2 i) p (q6 i)
                                                        (q8 i)) q14 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q95 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q99 :)
                                                      exact Transfer.doneClose _ _ q101); clear p x y integrate_shade d hp hx l u md f hf on off this; intro capture p capture capture capture d x y); exact ⟨_,fun _ => rfl⟩) (fun c _ => ?_)).trans ?_
  · unfold shade
    split
    · rw [mul_one]; exact on _ ‹_›
    · rw [mul_zero]; exact off _ ‹_›
  · rw [eval_mulNative (f := z.shade (z.fog (p := p) x y)) (hf := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                                        (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {x y : ℝ}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), (if Atlas.Fog
                                                                        (capture_3 p) x y i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) = f' i from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 _ _
                                                                         let q10 := fixed ℝ
                                                                         let q28 := chip z p
                                                                         let q46 : (Obj.El (Flag z p)) := fog z x y
                                                                         have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _
                                                                           (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q88 := (fun (q4 : ShelfModel.Sample → Nat.Primes)
                                                                           (q5 : Rep q1 p q4) => have q86 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                           (fixed ℕ) _ z.n _ q6 q11 q7 :); have q84 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q83 := (fun
                                                                           (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage
                                                                           (maps z) q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i))
                                                                           (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                                                                           (q15.run i)) q22 (Rep.reidx q5 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q23 (Rep.reidx q7 q15) :);
                                                                           have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q24 (Rep.reidx q9 q15) :); have q26 := (Transfer.Prog.models_push _
                                                                           (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q25 q17 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                           (ρ.2 ρ.1.1.1.2)) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q28 _ (fun i => Atlas.Chip (q16 i (q4
                                                                           (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i =>
                                                                           ℝ) q29 (@Transfer.tr_std q15.stage Type ℝ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q81 := (fun
                                                                           (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage x q18) => have q79 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q15.stage y q20) => have q73 := (fun
                                                                           (q32 : Obj.El (Arr q28 q10)) (q33 : Reidx q15.stage) (q34 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q33.run i) (q4 (q15.run (q33.run i)))) → ℝ)
                                                                           (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q33.run i)))
                                                                           (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q15) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                                                                           q4 (q15.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q5 q15) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run
                                                                           (q33.run i))) q37 (Rep.reidx (Rep.reidx q7 q15) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q33.run i))) q38
                                                                           (Rep.reidx (Rep.reidx q9 q15) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
                                                                           (fun i => q16 (q33.run i)) q39 (@Rep.reidx _ _ _ _ q16 q17 q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :);
                                                                           have q71 := (fun (q42 : Obj.El q28) (q43 : Reidx q33.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run
                                                                           (q43.run i)))))) (q45 : Rep q43.stage q42 q44) => have q47 := (@ite_internal q10 (q42 ∈ q46) (propDecidable (q42 ∈ q46)) 1 0 :);
                                                                           have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) (@Transfer.Prog.models_empty q43.stage)
                                                                           (@Transfer.tr_std q43.stage Type ℝ) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q33.run
                                                                           (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q33) q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q33.run (q43.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q33) q43) :);
                                                                           have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q33.run (q43.run i)))) q50 (Rep.reidx (Rep.reidx
                                                                           (Rep.reidx q7 q15) q33) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q33.run (q43.run i)))) q51 (Rep.reidx
                                                                           (Rep.reidx (Rep.reidx q9 q15) q33) q43) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                                                           (maps z) _ (fun i => q16 (q33.run (q43.run i))) q52 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q33) q43) :); have q54 := (Transfer.Prog.rep_readType _
                                                                           (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q28 _ (fun i => Atlas.Chip
                                                                           (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q55 (@Transfer.tr_std q43.stage Type Prop) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) q10 _ x _ (fun i => q18 (q33.run (q43.run i))) q53 (Rep.reidx (Rep.reidx q19 q33) q43) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ y _
                                                                           (fun i => q20 (q33.run (q43.run i))) q57 (Rep.reidx (Rep.reidx q21 q33) q43) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@fog._proof_1 qi1 z p x y) _ q58 :);
                                                                           have q60 := (@Transfer.Prog.models_push q43.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q28 (fixed Prop)) (Transfer.Prog.push
                                                                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q28)
                                                                           (fixed Prop)) q46 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run (q43.run i)))))⟩, Prop⟩) (fun i => Atlas.Fog (q16 (q33.run
                                                                           (q43.run i)) (q4 (q15.run (q33.run (q43.run i))))) (q18 (q33.run (q43.run i))) (q20 (q33.run (q43.run i)))) q56 q59 :); have q61 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ρ.1.1.2) q28 _ q42 _ q44 q60 q45 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q28 (fixed Prop) q46 q42) _ q61 :);
                                                                           have q63 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q46 q42) _ (fun i => Atlas.Fog (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run
                                                                           (q43.run i))))) (q18 (q33.run (q43.run i))) (q20 (q33.run (q43.run i))) (q44 i)) (@Transfer.Prog.models_empty q43.stage) q62 :);
                                                                           have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q42 ∈ q46)) _
                                                                           (fun i => Atlas.Fog (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run (q43.run i))))) (q18 (q33.run (q43.run i))) (q20 (q33.run (q43.run i))) (q44 i)) q48
                                                                           (Transfer.rep_truthData (q42 ∈ q46) _ q64) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q10 _ 1 _ (fun i => 1) q65
                                                                           (@Transfer.tr_std q43.stage ℝ 1) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ 0 _ (fun i => 0) q66 (@Transfer.tr_std q43.stage ℝ 0) :);
                                                                           have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q10 (truthData (q42 ∈ q46)) 1 0) _ q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (@ieval._proof_1 q28 q10 q32 q42) _ (@Transfer.Prog.models_push _ _ _ q28 _ q42 _ q44 (@Transfer.Prog.models_push _ _ _ _ _ q32 _ _
                                                                           (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ q55 (@Transfer.tr_std q43.stage Type ℝ)) (@Rep.reidx _ _ _ q32 q34 q35 q43)) q45) :); (Transfer.tr_eq _ _
                                                                           (shade z q46 q42) (ieval q32 q42) _ _ (Transfer.rep_rewrite _ _ _ q47 _ _ q68) q69 :) :); (@Transfer.tr_all q33.stage q28 (fun i => Atlas.Chip (q16 (q33.run i) (q4
                                                                           (q15.run (q33.run i))))) (fun i => shade z q46 i = ieval q32 i) (fun i i_1 => (if Atlas.Fog (q16 (q33.run i) (q4 (q15.run (q33.run i)))) (q18 (q33.run i)) (q20
                                                                           (q33.run i)) i_1 then 1 else 0) = q34 i i_1) q41 q71 :) :); have q74 := (@Transfer.tr_ex q15.stage (Arr q28 q10) (fun i => Atlas.Chip (q16 i (q4 (q15.run i))) → ℝ)
                                                                           (fun f' => ∀ (i : Obj.El q28), shade z q46 i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q16 i (q4 (q15.run i)))), (if Atlas.Fog (q16 i (q4 (q15.run i))) (q18 i)
                                                                           (q20 i) i_1 then 1 else 0) = f' i_1) q31 q73 :); have q77 := (fun (q75 : ShelfModel.Sample) => @q0 (q2 (q15.run q75)) (q4 (q15.run q75)) (q6 (q15.run q75)) (q8
                                                                           (q15.run q75)) (q16 q75) (q18 q75) (q20 q75) :); (Transfer.doneBase q15.stage _ (Transfer.finish (Native (shade z q46)) _ q74 q77) :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q81 :) :);
                                                                           (Transfer.discharge _ _ (atlases z) _ _ q14 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q1 Type ℕ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q88 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q90 :)
                                                                         exact Transfer.doneClose _ _ q92); rename_i qc1 _; clear p x y integrate_shade hp hx l u f hf on off this qc1; intro capture p capture capture capture x y); exact ⟨_,fun _ => rfl⟩)]
    exact (z.fog_measure hp hx l u).mul_left md


end Params
end OAI.NumberTheory.RankCircuits.Square
