-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Torsion
public import OAI.NumberTheory.EllipticRank.Down.Pencil
public import OAI.NumberTheory.EllipticRank.Dense.Path

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense.Polar
open NSA Growth Obj Runner
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

/-- One pencil step. -/
def Fork {m : ℕˢ} (hm : G.Mod m) (U : X.Sub) (f : X ⟶ₕ X)
    (child : HFin m → (X ⟶ₕ X)) : Prop :=
  ∃ a b z : X ⟶ₕ X, z.image U ≤ U ∧ f = a + z.comp b ∧
    ∀ i, child i = a + num (hval i) (mod_val i hm) • b ∧
      z.comp (child i) = (child i).comp z

/-- Leakage from a cut into the quotient. -/
def loss (U : X.Sub) (f : X ⟶ₕ X) := (f.image U).leak U

lemma legal_loss : Legal (@loss G κ C) := by unfold loss; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_2) (Plot.app
                                               (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.app
                                               (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                               (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))

/-- Some child retains almost all the leakage. -/
lemma pick [Flat X] {m : ℕˢ} {hm : G.Mod m} (mp : 0 < m)
    {U : X.Sub} {f : X ⟶ₕ X} {child : HFin m → (X ⟶ₕ X)}
    (h : Fork hm U f child) (lc : Legal child) :
    ∃ i, (G.res m - 1) * loss U f ≤ G.res m * loss U (child i) := by
  have := Scale.small_hFin hm
  have : Nonempty (HFin m) := by (suffices q0 : ∀ {m : ℕ}, 0 < m → Nonempty (Fin m) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                       have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 < ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2
                                       (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_nonempty
                                       (HFin m) _ q10) (fun (q11 : ShelfModel.Sample) => q0 (q8 q11)) :); (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ mp _ q6 q13 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                     exact Transfer.doneClose _ _ q16); clear m hm mp child h lc this; intro m mp); exact ⟨⟨0,mp⟩⟩
  obtain ⟨a,b,z,hz,rfl,hc⟩ := h
  let t i := Hom.scalar X (num (hval i) (mod_val i hm))
  have stable : ∀ i W, (t i).image W ≤ W := fun _ _ =>
    Hom.image_le_iff.mpr fun _ => smul_mem _
  have inj : ∀ i j, i ≠ j → (t i - t j).Injective := by
    intro i j h
    unfold t; rw [← Hom.scalar_sub]
    apply Flat.inj; rw [sub_ne_zero]
    intro e
    have eq : hval i = hval j := hnatCast_inj.mp (congrArg Subtype.val e)
    apply h
    (suffices q0 : ∀ {m : ℕ} (i j : Fin m), i.val = j.val → i = j from (by
        set_option backward.isDefEq.respectTransparency false in
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q26 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q25 := (fun (q11 : Reidx q6.stage)
          (q12 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q11.run i)))) (q13 : Rep q11.stage j q12) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ m _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ m _ (Rep.reidx q3 q6) q11)) (@Rep.reidx _ _ _ i q7 q8 q11)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ m _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q6) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ j _ q12 q15 q13 :);
          have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m j) _ q16 :); have q23 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), (q7 (q11.run (q18.run i))).val = (q12 (q18.run i)).val) => have q21 := (fun
          (q20 : ShelfModel.Sample) => q0 _ _ (q19 q20) :); have q22 := (Transfer.finish _ _ (@Transfer.tr_eq _ _ _ i j _ _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q7 q8 q11) q18) (@Rep.reidx _ _ _ j q12 q13 q18)) q21 :);
          (Transfer.doneBase q18.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ eq _ (Transfer.tr_eq _ _ (hval i) (hval j) _ _ q14 q17) q23 :) :); (Transfer.discharge _ _ (HFin m) _ _ q10 q25 :) :); (Transfer.discharge _ _
          (HFin m) _ _ q5 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
        exact Transfer.doneClose _ _ q29); rename_i qc0; clear m hm mp child lc qc0 this hc t stable i j h e eq; intro m i j eq)
    exact Fin.ext eq
  have q := Pencil.eval (lp := by exact fun I => lc I) U U a b t stable inj child (fun i => (hc i).1) z 0 (by
    intro s _
    apply (Pencil.roughNoise (lp := by exact fun I => lc I) U U child z z (fun i => (hc i).2) s).trans
    rw [Sub.leak_eq_zero.mpr hz, add_zero, mul_zero])
  rw [hcard_hFin, sub_zero] at q
  obtain ⟨i,hi⟩ := Legal.exists_max (f := fun i => loss U (child i)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_loss J) (legal_auto X J)) (legal_auto U J)) (Plot.app (lc J) ‹Plot x›))
  refine ⟨i, q.trans ?_⟩
  simpa only [Scale.sum_const,loss,hcard_hFin] using Scale.sum_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_loss J) (legal_auto X J)) (legal_auto U J)) (Plot.app (lc J) ‹Plot x›))
    (by exact fun I => plot_fun fun J r x a => legal_auto (loss U (child i)) J) hi

private lemma faster {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y m M j j' : R} (hj' : 0 ≤ j') (hj : j' + 1 ≤ j) (hM : j < M) (hm : M < m)
    (hx : 0 < (M-j)*x) (h : (m-1)*x ≤ m*y) :
    (M-j)*x < (M-j')*y := by
  have xp : 0 < x := pos_of_mul_pos_right hx (by linarith)
  have s : (M-j)*m < (M-j')*(m-1) := by
    linarith only [hm,hj',mul_le_mul_of_nonneg_right hj (show 0 ≤ m by linarith)]
  rw [← mul_lt_mul_iff_right₀ (show 0 < m by linarith)]
  linarith only [mul_lt_mul_of_pos_right s xp,
    mul_le_mul_of_nonneg_left h (show 0 ≤ M-j' by linarith)]

def samples (k : ℕˢ) := 4 * k + 4

/-- Budget to walk the pencil tree of depth `k`. -/
structure Ready (G : Scale) (k : ℕˢ) : Prop where
  mod : G.Mod k
  cost : Testable (HFin k ⟶ᵢ HFin (samples k))

lemma Ready.samples_mod {k} (r : Ready G k) : G.Mod (samples k) := by
  unfold samples; push_cast; (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                              let q3 : (Hy ℝ) := 4 * hnatCast k
                              let q4 := q3 + 4
                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                              let q8 := Tropic.Step.one q7
                              have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                              let q12 := Tropic.Step.two q7
                              have q13 := Tropic.Op.scaleMul q7 4 (hnatCast k) q3 1 4 rfl (Tropic.Op.castRow q7 4)
                              let q14 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => hnatCast k) (Tropic.fork q7 3 (fun h => 4) fun h => q3)) }
                              have q15 := Tropic.spot_intro q7 q14 2 (hnatCast k) 23 rfl rfl
                              have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q14 4 q3 23 rfl rfl) _ _ q15 _ _ q13
                              have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 4 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q4 23 rfl rfl) rfl
                              have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                              have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.rscale q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 23 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 0 q8 23 rfl rfl) 1 4
                                (@Tropic.Op.castRow q7 4))) _ q18
                              have q22 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) 23 rfl rfl
                              have q35 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                              have q37 := fun (q1 : ¬Scale.Mod G q4) => have q24 := (fun (q20 : Tropic.Cmp q7 q12 q4 q8) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q4 23 rfl rfl) _ _
                                (Tropic.spot_intro q7 q14 0 q8 23 rfl rfl) q20 (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q7 q14 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q4 23 rfl rfl) q1 q10 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofSmall q7 q14 false q4 true q8
                                (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q7 q14 0 q8 23 rfl rfl) q24 :); have q26 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q25 4 :); have q31 := (fun
                                (q11 : ¬Tropic.Cmp q7 q12 q4 (hnatCast k)) => have q27 := (Tropic.Lin.times q7 q14 false q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q11) 4 :);
                                have q28 := (Tropic.Lin.plus q7 q14 false q4 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 4) q26 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 4) q27 :);
                                have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q19) _ q28 :); (Tropic.Lin.finish q7 q14 false q4 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q7 _ 1 q4 23 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 4))))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 4)))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 23 0))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 4))) q29 0 (@Tropic.checked q7 q14 _ 23 rfl rfl) (Tropic.Step.cmp_z q7
                                (Scale.v G) q4 q8 q1) :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _
                                (Tropic.spot_intro q7 q14 0 q8 23 rfl rfl) (mod r) q32 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q4 23 rfl rfl) _ _ q15
                                (Classical.byContradiction q31) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q8 23 rfl rfl) _ _
                                (Tropic.spot_intro q7 q14 1 q4 23 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
                              exact Classical.byContradiction q37)

set_option maxHeartbeats 4000000 in
/-- Pencil descent: stability propagates from leaves to root. No external induction: scaled
leakage merit forces this via `descend`. -/
lemma stable [Flat X] {k} (r : Ready G k) (U : X.Sub) {S : NSA.Obj.{0}}
    (ok : ℕˢ → S → Prop) (op : S → (X ⟶ₕ X))
    (next : Arr ℕˢ (Arr S (Arr (HFin (samples k)) S)))
    (base : ∀ x, ok 0 x → (op x).image U ≤ U)
    (step : ∀ j x, j < k → ok (j+1) x →
      (∀ i, ok j (next j x i)) ∧
      Fork r.samples_mod U (op x) (fun i => op (next j x i)))
    (x) (hx : ok k x) (lok : Legal ok) (lop : Legal op) :
    (op x).image U ≤ U := by
  have smp : 0 < samples k := by (suffices q0 : ∀ {k : ℕ}, 0 < Nat.cast 4 * k + Nat.cast 4 from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                     have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                       have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q2
                                       (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _
                                       (fun i => Nat.cast 4 * q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q7 (@Transfer.tr_std q1 ℕ
                                       (Nat.cast 4)) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _
                                       (fun i => Nat.cast 4 * q2 i + Nat.cast 4) q4 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) =>
                                       @q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                     exact Transfer.doneClose _ _ q16); clear k r next step hx; intro k); push_cast; omega
  have := Scale.small_hFin (G := G) (n := k+1) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (Hy ℝ) := hnatCast k + 1
                                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                               let q6 := Tropic.Step.one q5
                                                               have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                               let q10 := Tropic.Step.two q5
                                                               have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) 2 (hnatCast k) 7 rfl rfl
                                                               have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) 0 q6 7 rfl rfl
                                                               have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) 1 q2 7 rfl rfl
                                                               have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                               have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                               have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                               have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _
                                                                 (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun
                                                                 (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast k)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18)
                                                                 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                 (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                                 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Ready.mod r) q22 (Tropic.Mag.rootMark q5
                                                                 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                                                 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                               exact Classical.byContradiction q27))
  have : Nonempty (HFin (samples k)) := by (suffices q0 : ∀ {k : ℕ}, 0 < Nat.cast 4 * k + Nat.cast 4 → Nonempty (Fin (Nat.cast 4 * k + Nat.cast 4)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                               have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                 have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _
                                                 (@Transfer.Prog.models_push q1 _ _ _ _ k _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q2 i) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q7 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                                 (4 * k) 4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q2 i + Nat.cast 4) q4 q9 :);
                                                 have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q22 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), 0 < Nat.cast 4 * q2
                                                 (q12.run i) + Nat.cast 4) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _
                                                 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ k q2 q3 q12)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                 (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i =>
                                                 Nat.cast 4) q15 (@Transfer.tr_std q12.stage ℕ (Nat.cast 4)) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q16 :);
                                                 have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q2 (q12.run i) + Nat.cast 4) (@Transfer.Prog.models_empty q12.stage) q17 :);
                                                 have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin (samples k)) _ q19) (fun (q20 : ShelfModel.Sample) => q0
                                                 (q13 q20)) :); (Transfer.doneBase q12.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ smp _ q11 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                               exact Transfer.doneClose _ _ q25); clear k r next step hx smp this; intro k smp); exact ⟨⟨0,smp⟩⟩
  have := r.cost
  let pull : Arr (ℕˢ ×ᵢ S) (Arr (HFin (samples k)) (ℕˢ ×ᵢ S)) :=
    Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ℕ → (delta% (delta% ρ.1).2) → Fin (Nat.cast (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4)) → (delta% (delta% ρ.1).2))) (fun
      (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ℕ → (delta% (delta% ρ.1).2) → Fin (Nat.cast (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4)) → (delta% (delta% ρ.1).2))) => ℕ × (delta% (delta% (delta% ρ.1).1).2) → Fin (Nat.cast
      (nat_lit 4) * (delta% (delta% ρ.1).2) + Nat.cast (nat_lit 4)) → ℕ × (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ℕ → (delta% (delta% ρ.1).2) → Fin (Nat.cast
      (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4)) → (delta% (delta% ρ.1).2))) (y : ℕ × (delta% (delta% (delta% ρ.1).1).2)) (i : Fin (Nat.cast (nat_lit 4) * (delta% (delta% ρ.1).2) + Nat.cast (nat_lit 4))) =>
      ((delta% y.1) - OfNat.ofNat (nat_lit 1), (delta% ρ.2) ((delta% y.1) - OfNat.ofNat (nat_lit 1)) (delta% y.2) i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) =>
      ℕ → (delta% (delta% ρ.1).2) → Fin (Nat.cast (nat_lit 4) * (delta% ρ.2) + Nat.cast (nat_lit 4)) → (delta% (delta% ρ.1).2)) (Arr (fixed ℕ) (Arr S (Arr (HFin (samples k)) S))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
      (ρ : (_ : PUnit.{1}) × Type) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) k) next) (Arr (ProdObj (fixed ℕ) S) (Arr (HFin (samples k)) (ProdObj
      (fixed ℕ) S))) (by
        (set_option backward.isDefEq.respectTransparency false in
         let q4 := GermKit.U.standard Type
         have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
         let q16 := HFin (samples k)
         let q20 := Arr q16 S
         let q28 := Arr (fixed ℕ) (Arr S q20)
         let q35 := ProdObj (fixed ℕ) S
         have q54 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :); have q52 := (fun
           (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q50 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 k q5) =>
           have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
           (@Transfer.tr_std q1 ℕ _)) q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q5 i) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _
           (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q11 (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q12 :);
           have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q5 i + Nat.cast 4) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
           Fin ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (Nat.cast 4 * q5 i + Nat.cast 4)) (@Transfer.Prog.models_empty q1) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
           Type) q4 _ S _ q2 q17 q3 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin
           (Nat.cast 4 * q5 i + Nat.cast 4) → q2 i) q8 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr S q20) _ (fun i => q2 i → Fin
           (Nat.cast 4 * q5 i + Nat.cast 4) → q2 i) q7 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q49 := (fun (q25 : Reidx q1) (q26 : (i : ShelfModel.Sample) → ℕ → q2 (q25.run i) → Fin
           (Nat.cast 4 * q5 (q25.run i) + Nat.cast 4) → q2 (q25.run i)) (q27 : Rep q25.stage next q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q25.run i)) (@Transfer.Prog.models_empty q25.stage)
           (Rep.reidx q3 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q5 (q25.run i)) q29 (Rep.reidx q6 q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → Fin
           (Nat.cast 4 * ρ.2 + Nat.cast 4) → ρ.1.2) q28 _ next _ q26 q30 q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q25.stage)
           (@Transfer.tr_std q25.stage Type ℕ) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q25.run i)) q32 (Rep.reidx q3 q25) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
           ρ.1.2 × ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => ℕ × q2 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
           (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q6 q25)) :);
           have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (4 * k) _ (fun i => Nat.cast 4 * q5 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
           (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q38 (@Transfer.tr_std q25.stage ℕ (Nat.cast 4)) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (4 * k) 4) _ q39 :);
           have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q5 (q25.run i) + Nat.cast 4) (@Transfer.Prog.models_empty q25.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _
           (fun ρ => Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => Fin (Nat.cast 4 * q5 (q25.run i) + Nat.cast 4)) (@Transfer.Prog.models_empty q25.stage) q42 :);
           have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => ℕ × q2 (q25.run i)) q43 q34 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _
           (fun ρ => Type) q4 _ (Arr q16 q35) _ (fun i => Fin (Nat.cast 4 * q5 (q25.run i) + Nat.cast 4) → ℕ × q2 (q25.run i)) q36 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :);
           have q48 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ℕ → ρ.1.2 → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ρ.1.2)) (fun ρ => ℕ × ρ.1.1.2 → Fin (Nat.cast 4 * ρ.1.2 + Nat.cast 4) → ℕ × ρ.1.1.2)
           (fun ρ y i => (y.1 - 1, ρ.2 (y.1 - 1) y.2 i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ → ρ.1.2 → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ρ.1.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
           (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) k) next) (Arr q35 (Arr q16 q35)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q25.run i)⟩, q5 (q25.run i)⟩, q26 i⟩) q31 q47 :);
           (Transfer.doneBase q25.stage _ q48 :) :); (Transfer.discharge _ _ q28 _ _ q24 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q52 :)
         exact Transfer.doneClose _ _ q54))
  let live (y : ℕˢ ×ᵢ S) := ifst y ≤ k ∧ ok (ifst y) (isnd y)
  let M := G.res k + 1
  have mg {j : ℕˢ} (h : j ≤ k) : G.Mod j := by
    have : (j : ℝˢ) ≤ k := hnatCast_le.mpr h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast j
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := Tropic.Op.sub q5 q2 (hnatCast k)
     let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => q10) }
     have q12 := Tropic.spot_intro q5 q11 2 (hnatCast k) 7 rfl rfl
     have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast k)) this
     have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
     have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q27 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast j) q17 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q18 :) :); have q21 := (fun
       (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast k)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
       (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
       have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (Ready.mod r) q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
     exact Classical.byContradiction q27)
  let merit (y : ℕˢ ×ᵢ S) (_ : live y) :=
    (M - G.res (ifst y : ℕˢ))*loss U (op (isnd y))
  suffices h : merit (ipair k x) (by simpa [live]) ≤ 0 by
    apply Sub.leak_eq_zero.mp
    have : loss U (op x) ≤ 0 := by simpa [merit,M] using h
    exact le_antisymm this (Sub.leak_nonneg _ _)
  refine NSA.Dense.descend k pull ifst live merit ?_ (ipair k x) (by simpa [live]) (by simp)
    (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
      ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) S) J) ‹Plot x›))
      (by unfold live; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) S) J) ‹Plot x›))) (legal_auto k J)))) (Plot.app (Plot.app (lok J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
      (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) S) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ =>
      ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℕ)) S) J) ‹Plot x›)))) ?_
  · intro y
    obtain ⟨j,z,rfl⟩ : ∃ j z, y = ipair j z := by (suffices q0 : ∀ {S : Type} (y : ℕ × S), ∃ j z, y = (j, z) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q35 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                                        (@Transfer.tr_std q1 Type ℕ) :); have q33 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q5 :); have q31 := (fun (q7 : Reidx q1)
                                                        (q8 : (i : ShelfModel.Sample) → ℕ × q2 (q7.run i)) (q9 : Rep q7.stage y q8) => have q26 := (fun (q10 : NSA.Obj.El (fixed ℕ)) (q11 : Reidx q7.stage) (q12 : ShelfModel.Sample → ℕ)
                                                        (q13 : Rep q11.stage q10 q12) => have q24 := (fun (q14 : NSA.Obj.El S) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q7.run (q11.run (q15.run i))))
                                                        (q17 : Rep q15.stage q14 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q15.stage)
                                                        (@Transfer.tr_std q15.stage Type ℕ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q11.run (q15.run i)))) q18
                                                        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ q10 _ (fun i => q12 (q15.run i)) q19 (Rep.reidx q13 q15) :);
                                                        have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q14 _ q16 q20 q17 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (fixed ℕ) S q10 q14) _ q21 :);
                                                        (Transfer.tr_eq _ _ _ (ipair q10 q14) _ _ (Rep.reidx (Rep.reidx q9 q11) q15) q22 :) :); (@Transfer.tr_ex q11.stage S (fun i => q2 (q7.run (q11.run i))) (fun z => y = ipair q10 z)
                                                        (fun i z => q8 (q11.run i) = (q12 i, z)) (Rep.reidx (Rep.reidx q3 q7) q11) q24 :) :); have q27 := (Transfer.tr_ex _ _ (fun j => ∃ z, y = ipair j z) (fun i j => ∃ z, q8 i = (j, z))
                                                        (@Transfer.tr_std q7.stage Type ℕ) q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q7.run q28)) (q8 q28) :); (Transfer.doneBase q7.stage _
                                                        (Transfer.finish _ _ q27 q29) :) :); (Transfer.discharge _ _ (ProdObj (fixed ℕ) S) _ _ q6 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q33 :)
                                                      exact Transfer.doneClose _ _ q35); clear S ok op next base step x hx lok lop pull live merit y; intro S y); exact ⟨_,_,rfl⟩
    intro hy pos
    obtain ⟨jk,oz⟩ : j ≤ k ∧ ok j z := by simpa [live] using hy
    simp only [merit,ifst_ipair,isnd_ipair] at pos
    rcases (show j = 0 ∨ ∃ l, j = l+1 from by
      (suffices q0 : ∀ (j : ℕ), j = 0 ∨ ∃ l, j = l + 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q12 := (fun (q5 : NSA.Obj.El (fixed ℕ))
            (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :);
            have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q6.stage ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q5 1) _ q10 :);
            (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q6) q11 :) :); have q13 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun l => j = l + 1) (fun i l => q2 i = l + 1) (@Transfer.tr_std q1 Type ℕ) q12 :); have q15 := (Transfer.finish _ _
            (Transfer.tr_or _ _ _ _ q4 q13) (fun (q14 : ShelfModel.Sample) => q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
          exact Transfer.doneClose _ _ q18); clear j hy jk oz pos; intro j); exact Nat.eq_zero_or_pos j |>.imp_right fun h => ⟨j-1,by omega⟩) with
      rfl | ⟨l,rfl⟩
    · rw [loss, Sub.leak_eq_zero.mpr (base z oz), mul_zero] at pos
      exact False.elim (lt_irrefl _ pos)
    have lk := hnat_lt.mpr jk
    obtain ⟨kids,fp⟩ := step l z lk oz
    obtain ⟨i,hi⟩ := pick (lc := by exact fun I => plot_fun fun J r x a => Plot.app (lop J) (Plot.app (legal_ieval_const (ieval (ieval next l) z) J) ‹Plot x›)) smp fp
    refine ⟨i, ?_⟩
    have : pull (ipair (l+1) z) i = ipair l (next l z i) := by (suffices q0 : ∀ {x46 : Type}, ∀ {x47 : ℕ}, ∀ (x48 : ℕ → x46 → Fin (Nat.cast (nat_lit 4) * x47 + Nat.cast (nat_lit 4)) → x46), ∀ (x49 : ℕ), ∀ (x50 : x46), ∀ (x51 : Fin (Nat.cast
                                                                  (nat_lit 4) * x47 + Nat.cast (nat_lit 4))), @Eq (ℕ × x46) ((fun (y : Prod Nat x46) (i : Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
                                                                  (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 4)) x47) (@Nat.cast Nat instNatCastNat (nat_lit 4)))) => @Prod.mk Nat x46 (@HSub.hSub Nat Nat Nat
                                                                  (@instHSub Nat instSubNat) (@Prod.fst Nat x46 y) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (x48 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat)
                                                                  (@Prod.fst Nat x46 y) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Prod.snd Nat x46 y) i)) (@Prod.mk Nat x46 (@HAdd.hAdd Nat Nat Nat
                                                                  (@instHAdd Nat instAddNat) x49 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) x50) x51) (x49, x48 x49 x50 x51) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   let q4 := GermKit.U.standard Type
                                                                   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                                   let q10 := 4 * k
                                                                   let q17 := HFin (samples k)
                                                                   let q21 := Arr q17 S
                                                                   let q24 := Arr S q21
                                                                   let q30 := Arr (fixed ℕ) q24
                                                                   let q45 := ProdObj (fixed ℕ) S
                                                                   let q46 := Arr q17 q45
                                                                   let q47 := ipair (l + 1) z
                                                                   let q48 := ieval pull q47
                                                                   let q103 := Arr q45 q46
                                                                   have q110 := fun (q62 : ShelfModel.Stage) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q62)
                                                                     (@Transfer.tr_std q62 Type ℕ) :); have q108 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q62 S q63) => have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q4 _ S _ q63 (@Transfer.Prog.models_empty q62) q64 :); have q106 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q62 k q65) =>
                                                                     have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q62 _ _ _ _ k _ q65 (@Transfer.Prog.models_push q62
                                                                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q62) (@Transfer.tr_std q62 ℕ _)) q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _
                                                                     (fun i => Nat.cast 4 * q65 i) (@Transfer.Prog.models_empty q62) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q70
                                                                     (@Transfer.tr_std q62 ℕ (Nat.cast 4)) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 4) _ q71 :);
                                                                     have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q65 i + Nat.cast 4) (@Transfer.Prog.models_empty q62) q72 :);
                                                                     have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin
                                                                     (Nat.cast 4 * q65 i + Nat.cast 4)) (@Transfer.Prog.models_empty q62) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q63 q75 q64 :);
                                                                     have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Fin
                                                                     (Nat.cast 4 * q65 i + Nat.cast 4) → q63 i) q68 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :);
                                                                     have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q63 i → Fin (Nat.cast 4 * q65 i + Nat.cast 4) → q63 i) q67 q79 :);
                                                                     have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q80 :); have q105 := (fun (q82 : Reidx q62) (q83 : (i : ShelfModel.Sample) → ℕ → q63 (q82.run i) → Fin
                                                                     (Nat.cast 4 * q65 (q82.run i) + Nat.cast 4) → q63 (q82.run i)) (q84 : Rep q82.stage next q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
                                                                     (fun i => q63 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q64 q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i =>
                                                                     q65 (q82.run i)) q85 (Rep.reidx q66 q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ → ρ.1.2 → Fin
                                                                     (Nat.cast 4 * ρ.2 + Nat.cast 4) → ρ.1.2) q30 _ next _ q83 q86 q84 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
                                                                     (@Transfer.Prog.models_empty q82.stage) (@Transfer.tr_std q82.stage Type ℕ) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q63
                                                                     (q82.run i)) q88 (Rep.reidx q64 q82) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q4 _ q45 _ (fun i => ℕ × q63 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                     (@Transfer.Prog.models_empty q82.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q66 q82)) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _
                                                                     (fun i => Nat.cast 4 * q65 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i =>
                                                                     Nat.cast 4) q93 (@Transfer.tr_std q82.stage ℕ (Nat.cast 4)) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 4) _ q94 :);
                                                                     have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q65 (q82.run i) + Nat.cast 4)
                                                                     (@Transfer.Prog.models_empty q82.stage) q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q4 _ q17 _ (fun i => Fin (Nat.cast 4 * q65 (q82.run i) + Nat.cast 4)) (@Transfer.Prog.models_empty q82.stage) q97 :); have q99 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Type) q4 _ q45 _ (fun i => ℕ × q63 (q82.run i)) q98 q90 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :);
                                                                     have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q46 _ (fun i => Fin (Nat.cast 4 * q65 (q82.run i) + Nat.cast 4) → ℕ × q63 (q82.run i)) q91 q100 :);
                                                                     have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q101 :); have q104 := (@Transfer.Prog.fits q82.stage
                                                                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ℕ → ρ.1.2 → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ρ.1.2)) (fun ρ => ℕ × ρ.1.1.2 → Fin
                                                                     (Nat.cast 4 * ρ.1.2 + Nat.cast 4) → ℕ × ρ.1.1.2) (fun ρ y i => (y.1 - 1, ρ.2 (y.1 - 1) y.2 i)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
                                                                     ℕ → ρ.1.2 → Fin (Nat.cast 4 * ρ.2 + Nat.cast 4) → ρ.1.2) q30 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                     Type) q4 Transfer.Prog.empty S) k) next) q103 (fun i => ⟨⟨⟨PUnit.unit, q63 (q82.run i)⟩, q65 (q82.run i)⟩, q83 i⟩) q87 q102 :); (Transfer.doneBase q82.stage _ q104 :) :);
                                                                     (Transfer.discharge _ _ q30 _ _ q81 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type ℕ) q106 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q108 :)
                                                                   let q127 := ieval (ieval (ieval next l) z) i
                                                                   have q161 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                                                     (@Transfer.tr_std q1 Type ℕ) :); have q159 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q157 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 k q5) =>
                                                                     have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push q1 _ _ _ _ k _ q5 (@Transfer.Prog.models_push q1
                                                                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _
                                                                     (fun i => Nat.cast 4 * q5 i) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q12
                                                                     (@Transfer.tr_std q1 ℕ (Nat.cast 4)) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 4) _ q13 :);
                                                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q5 i + Nat.cast 4) (@Transfer.Prog.models_empty q1) q14 :);
                                                                     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin
                                                                     (Nat.cast 4 * q5 i + Nat.cast 4)) (@Transfer.Prog.models_empty q1) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 q18 q3 :);
                                                                     have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Fin
                                                                     (Nat.cast 4 * q5 i + Nat.cast 4) → q2 i) q8 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Type) q4 _ q24 _ (fun i => q2 i → Fin (Nat.cast 4 * q5 i + Nat.cast 4) → q2 i) q7 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                     ρ.1.2 → ρ.2) _ _ q25 :); have q156 := (fun (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → ℕ → q2 (q27.run i) → Fin (Nat.cast 4 * q5 (q27.run i) + Nat.cast 4) → q2
                                                                     (q27.run i)) (q29 : Rep q27.stage next q28) => have q154 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q27.stage l q31) => have q152 := (fun (q33 : Reidx q27.stage)
                                                                     (q34 : (i : ShelfModel.Sample) → q2 (q27.run (q33.run i))) (q35 : Rep q33.stage z q34) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@instMulHy._proof_1 ℕ instMulNat 4 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                     (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ k _ (@Rep.reidx q1 _ _ k q5 q6 q27) q33)) :); have q37 := (Transfer.Prog.models_push _
                                                                     (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 4 * q5 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) q36 :); have q38 := (Transfer.Prog.models_push _
                                                                     (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q37 (@Transfer.tr_std q33.stage ℕ (Nat.cast 4)) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@instAddHy._proof_1 ℕ instAddNat q10 4) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (samples k) _ (fun i => Nat.cast 4 * q5 (q27.run
                                                                     (q33.run i)) + Nat.cast 4) (@Transfer.Prog.models_empty q33.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q151 := (fun
                                                                     (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Fin (Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4)) (q44 : Rep q42.stage i q43) =>
                                                                     have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage ℕ
                                                                     (Nat.cast 4)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q5 (q27.run (q33.run (q42.run i)))) q49 (Rep.reidx (Rep.reidx
                                                                     (Rep.reidx q6 q27) q33) q42) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ q50 :); have q52 := (Transfer.Prog.models_push _
                                                                     (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 4 * q5 (q27.run (q33.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q51 :);
                                                                     have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q52 (@Transfer.tr_std q42.stage ℕ (Nat.cast 4)) :);
                                                                     have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 4) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                     (samples k) _ (fun i => Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4) (@Transfer.Prog.models_empty q42.stage) q54 :);
                                                                     have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => Fin (Nat.cast 4 * q5
                                                                     (q27.run (q33.run (q42.run i))) + Nat.cast 4)) (@Transfer.Prog.models_empty q42.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
                                                                     (fun i => ℕ) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type ℕ) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
                                                                     (q27.run (q33.run (q42.run i)))) q58 (Rep.reidx (Rep.reidx (Rep.reidx q3 q27) q33) q42) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :);
                                                                     have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => ℕ × q2 (q27.run (q33.run (q42.run i)))) q57 q60 :);
                                                                     have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ q30 _ next _ _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _
                                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q27) q33) q42)) (Rep.reidx (Rep.reidx
                                                                     (Rep.reidx q6 q27) q33) q42)) (@Rep.reidx _ q30 _ next _ (@Rep.reidx _ q30 _ next q28 q29 q33) q42)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Type) q4 _ q45 _ (fun i => ℕ × q2 (q27.run (q33.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q60 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                     ρ.1.2 → ρ.2) _ _ q61 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q46 _ (fun i => Fin (Nat.cast 4 * q5 (q27.run (q33.run
                                                                     (q42.run i))) + Nat.cast 4) → ℕ × q2 (q27.run (q33.run (q42.run i)))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q103 _ pull _
                                                                     (fun i y i_1 => (y.1 - 1, q28 (q33.run (q42.run i)) (y.1 - 1) y.2 i_1)) q114 q111 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q31
                                                                     (q33.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q32 q33) q42) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                     (fixed ℕ) _ 1 _ (fun i => 1) q116 (@Transfer.tr_std q42.stage ℕ 1) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat l 1) _ q117 :);
                                                                     have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ (l + 1) _ (fun i => q31 (q33.run (q42.run i)) + 1) q59 q118 :);
                                                                     have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ z _ (fun i => q34 (q42.run i)) q119 (Rep.reidx q35 q42) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@ipair._proof_1 (fixed ℕ) S (l + 1) z) _ q120 :); have q122 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                                                                     ρ.1.1.2) q45 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q103 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q45) q46) pull) q47 (fun i => ⟨⟨⟨PUnit.unit, ℕ × q2 (q27.run (q33.run (q42.run i)))⟩, Fin
                                                                     (Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4) → ℕ × q2 (q27.run (q33.run (q42.run i)))⟩, fun y i_1 => (y.1 - 1, q28 (q33.run (q42.run i))
                                                                     (y.1 - 1) y.2 i_1)⟩) (fun i => (q31 (q33.run (q42.run i)) + 1, q34 (q42.run i))) q115 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@ieval._proof_1 q45 q46 pull q47) _ q122 :); have q124 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q46
                                                                     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q45) q48 (fun i =>
                                                                     ⟨⟨PUnit.unit, Fin (Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4)⟩, ℕ × q2 (q27.run (q33.run (q42.run i)))⟩) (fun i i_1 => ((q31 (q33.run
                                                                     (q42.run i)) + 1, q34 (q42.run i)).1 - 1, q28 (q33.run (q42.run i)) ((q31 (q33.run (q42.run i)) + 1, q34 (q42.run i)).1 - 1) (q31 (q33.run (q42.run i)) + 1, q34
                                                                     (q42.run i)).2 i_1)) q61 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ i _ q43 q124 q44 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@ieval._proof_1 q17 q45 q48 i) _ q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q27.run (q33.run (q42.run i))))
                                                                     (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q27) q33) q42) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _
                                                                     (fun i => Fin (Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4) → q2 (q27.run (q33.run (q42.run i)))) q128 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                     (@Transfer.Prog.models_push _ _ _ q4 _ S _ _ q57 (Rep.reidx (Rep.reidx (Rep.reidx q3 q27) q33) q42))) :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                     ρ.1.2 → ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => q2 (q27.run (q33.run (q42.run i))) → Fin (Nat.cast 4 * q5 (q27.run
                                                                     (q33.run (q42.run i))) + Nat.cast 4) → q2 (q27.run (q33.run (q42.run i)))) q58 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q30 _ next _
                                                                     (fun i => q28 (q33.run (q42.run i))) q131 (@Rep.reidx _ q30 _ next _ (@Rep.reidx _ q30 _ next q28 q29 q33) q42) :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     ρ.1.1.2) (fixed ℕ) _ l _ (fun i => q31 (q33.run (q42.run i))) q132 (Rep.reidx (Rep.reidx q32 q33) q42) :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                                                                     (fixed ℕ) q24 next l) _ q133 :); have q135 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q24 (Transfer.Prog.push
                                                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q21) (ieval next l) (fun i => ⟨⟨PUnit.unit, q2 (q27.run
                                                                     (q33.run (q42.run i)))⟩, Fin (Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4) → q2 (q27.run (q33.run (q42.run i)))⟩) (fun i => q28 (q33.run (q42.run i)) (q31
                                                                     (q33.run (q42.run i)))) q129 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ z _ (fun i => q34 (q42.run i)) q135 (Rep.reidx q35 q42) :);
                                                                     have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S q21 (ieval next l) z) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
                                                                     (fun i => q2 (q27.run (q33.run (q42.run i)))) q57 (Rep.reidx (Rep.reidx (Rep.reidx q3 q27) q33) q42) :); have q139 := (@Transfer.Prog.models_push q42.stage
                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                     Type) q4 Transfer.Prog.empty q17) S) (ieval (ieval next l) z) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 4 * q5 (q27.run (q33.run (q42.run i))) + Nat.cast 4)⟩, q2 (q27.run
                                                                     (q33.run (q42.run i)))⟩) (fun i => q28 (q33.run (q42.run i)) (q31 (q33.run (q42.run i))) (q34 (q42.run i))) q138 q137 :); have q140 := (Transfer.Prog.models_push _
                                                                     (fun ρ => ρ.1.1.2) q17 _ i _ q43 q139 q44 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q17 S (ieval (ieval next l) z) i) _ q140 :);
                                                                     have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ l _ (fun i => q31 (q33.run (q42.run i))) q59 (Rep.reidx (Rep.reidx q32 q33) q42) :);
                                                                     have q143 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) S (Transfer.Prog.push
                                                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                     Type) q4 Transfer.Prog.empty (fixed ℕ)) S) l) q127 (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, q2 (q27.run (q33.run (q42.run i)))⟩, q31 (q33.run (q42.run i))⟩) (fun i => q28 (q33.run
                                                                     (q42.run i)) (q31 (q33.run (q42.run i))) (q34 (q42.run i)) (q43 i)) q142 q141 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1
                                                                     (fixed ℕ) S l q127) _ q143 :); have q145 := (Transfer.tr_eq _ _ (ieval q48 i) (ipair l q127) _ _ q126 q144 :); have q149 := (fun (q146 : ShelfModel.Sample) =>
                                                                     let q147 := (q33.run (q42.run q146) :); (@q0 (q2 (q27.run q147)) (q5 (q27.run q147)) (q28 q147) (q31 q147) (q34 (q42.run q146)) (q43 q146) :) :);
                                                                     (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q145 q149) :) :); (Transfer.discharge _ _ q17 _ _ q41 q151 :) :); (Transfer.discharge _ _ _ _ _
                                                                     (Rep.reidx q3 q27) q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℕ) q154 :) :); (Transfer.discharge _ _ q30 _ _ q26 q156 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q159 :)
                                                                   exact Transfer.doneClose _ _ q161); rename_i qc1 qc0; clear k r S ok op next base step x hx lok lop smp qc1 qc0 this pull live M mg merit z l hy jk oz pos lk kids fp i hi; intro S k next l z i); simp
    rw [this]
    refine ⟨by simpa [live,lk.le] using kids i, by simp, ?_⟩
    simp only [merit,ifst_ipair,isnd_ipair]
    refine faster (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.res G (hnatCast l)
                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                       let q6 := Scale.R.val q2
                       have q7 := Tropic.Op.impApp _ _ (@Scale.res_approx G (hnatCast l)) (mg (LT.lt.le lk))
                       let q8 := Tropic.Step.one q5
                       have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 (hnatCast l - q6)) (@Iff.refl _) q7
                       let q13 := Tropic.Step.two q5
                       let q16 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                       let q25 := Scale.R.val M - Scale.R.val (Scale.res G (hnatCast (l + 1)))
                       let q26 := M - Scale.res G (hnatCast (l + 1))
                       have q28 := fun (q24 : Tropic.Good q5 false false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (q26 * loss U (op z)))) (¬Tropic.Good q5 true true (Scale.R.val q26 * Scale.R.val
                         (loss U (op z)))) (@Tropic.Op.ltNot q5 _ _) (@Iff.mp _ _ (@RTrop.lt G _ _) pos) (@Tropic.Step.of_zero q5 _ _ (@Tropic.Step.prod_left q5 q25 _ _ rfl q24))
                       have q29 := Tropic.Step.cmp_link q5 (Scale.v G) q25 q8 (@Scale.R.mod G q26) q28
                       let q30 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast l - q6) (Tropic.fork q5 1 (fun h => q6) fun h => hnatCast l)) (Tropic.fork q5 3 (fun h => q16) (Tropic.fork q5 4
                         (fun h => Tropic.Step.zero q5) fun h => q8)) }
                       have q33 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q5 q30 _ (@Tropic.Lin.radd q5 q30 q16 _ (Tropic.spot_intro q5 q30 3 q16 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q30 1 q6 9 rfl rfl) _ _
                         (@Tropic.spot_intro q5 q30 4 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                       have q34 := Tropic.spot_intro q5 q30 4 (Tropic.Step.zero q5) 9 rfl rfl
                       have q44 := Tropic.spot_intro q5 q30 0 (hnatCast l - q6) 9 rfl rfl
                       have q45 := Tropic.spot_intro q5 q30 2 (hnatCast l) 9 rfl rfl
                       have q46 := Tropic.Lin.ofGood _ _ true q6 false _ _ q45 (trop_hnatCast l)
                       have q48 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.radd q5 q30 _ _ q44 q6 _ (Tropic.spot_intro q5 q30 1 q6 9 rfl rfl) _ _ q45 (@Tropic.Op.subRow q5 _ q6))
                       have q52 := fun (q1 : ¬0 ≤ q2) => have q12 := (fun (q10 : Tropic.Good q5 false false q6) => have q11 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q5 q6 false q10) :);
                         (q1 q11 :) :); have q20 := (fun (q17 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q18 := (Tropic.Step.of_zero q5 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q6) q17) :); have q19 := (@Iff.mpr _
                         (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) q18 :); (q1 q19 :) :); have q21 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q20) :); have q23 := (fun (q15 : ¬Tropic.Cmp q5
                         (Scale.v G) q8 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q16) (@Iff.refl _) q21 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q30 5 q8 9 rfl rfl) _ _
                         (Tropic.spot_intro q5 q30 3 q16 9 rfl rfl) (Classical.byContradiction q23) q29 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q29 :);
                         have q39 := (fun (q32 : ¬Tropic.Cmp q5 q13 q16 q6) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q30 1 q6 9 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Lin.ofGood _ _ false q16 true _ _ q34 rfl) (Tropic.Pack.spot (Nat.pow 9 1)) q35 :); (Tropic.Lin.finish q5 q30 false q16 true (Tropic.Pack.spot (Nat.pow 9 3))
                         (Tropic.spot_intro q5 q30 3 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0
                         (@Tropic.checked q5 q30 _ 9 rfl rfl) q37 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q30 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q5 q30 1 q6 9 rfl rfl) (Classical.byContradiction q39) q37
                         (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q43 := (fun (q3 : Tropic.Promo q5 true q6 (hnatCast l - q6)) => have q14 := (Tropic.Step.cmp_link _ q13 _ _ (@Tropic.Step.promo_cmp q5 q6 _ _ q3) q12 :);
                         have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q30 _ q13 q6 _ (@Tropic.spot_intro q5 q30 1 q6 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q30 0 _ 9 rfl rfl) (@Tropic.Step.promo_cmp q5 q6 _ _ q3) q12
                         (@Tropic.Mag.twoMark q5 _)) _ q40 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q9 q14 _ (Tropic.Mag.plus _ _ _ _ q31 _ q41)
                         (@Tropic.checked q5 q30 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 2)) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))
                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q43) :); have q50 := (fun (q49 : Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 q2) q49) :);
                         (Tropic.Lin.finish q5 q30 true q6 false (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                            (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))
                            (Tropic.Lin.plus _ _ _ _ _ q48 _ q47) 0 (@Tropic.checked q5 q30 _ 9 rfl rfl) q50 :)
                       exact Classical.byContradiction q52)) (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := Scale.res G (hnatCast l) + 1
                                                                             let q3 : (Hy ℝ) := hnatCast l + 1
                                                                             let q4 := Scale.res G q3
                                                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                             let q8 := Tropic.Step.one q7
                                                                             let q10 := Scale.R.val q4
                                                                             let q11 := q3 - q10
                                                                             let q13 := Scale.R.val (Scale.res G (hnatCast l))
                                                                             let q14 := @Tropic.Op.sub q7 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@Scale.R.val G 1)) q10
                                                                             let q15 := @Tropic.Basis.mk q7 19 (@Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q3) (Tropic.fork q7 2 (fun h => hnatCast l)
                                                                               fun h => q11)) (@Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => q13) (@Tropic.fork q7 6 (fun (h : ℕ) => @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                                                               (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@Scale.R.val G 1)) (Tropic.fork q7 7 (fun h => q10) fun h => hnatCast l - q13))))
                                                                             have q16 := Tropic.spot_intro q7 q15 6 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@Scale.R.val G 1)) 19 rfl rfl
                                                                             have q17 := @Eq.refl (Hy ℝ) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q13 (@Scale.R.val G 1))
                                                                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) _ _ q16 q17
                                                                             have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q15 q14 _ (@Tropic.spot_intro q7 q15 4 q14 19 rfl rfl) q10 _
                                                                               (@Tropic.spot_intro q7 q15 7 q10 19 rfl rfl) _ _ q16 (@Tropic.Op.subRow q7 _ q10))
                                                                             have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 7 q10 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) (Tropic.Op.subRow q7 q3 q10)
                                                                             have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 2 _ 19 rfl rfl) q8 _
                                                                               (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q3 _ (@Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) rfl)) _ q20
                                                                             have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 8 _ 19 rfl rfl) q13 _
                                                                               (Tropic.spot_intro q7 q15 5 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 2 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q13))) _ q21
                                                                             have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q22
                                                                             have q25 := Tropic.Op.impApp _ _ (@Scale.res_approx G (hnatCast l)) (mg (LT.lt.le lk))
                                                                             have q26 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 (hnatCast l - q13)) (@Iff.refl _) q25
                                                                             let q28 := Scale.R.val q2
                                                                             let q31 := Tropic.Step.two q7
                                                                             let q42 := Scale.R.val M - Scale.R.val (Scale.res G (hnatCast (l + 1)))
                                                                             let q43 := M - Scale.res G (hnatCast (l + 1))
                                                                             have q45 := fun (q41 : Tropic.Good q7 false false q42) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (q43 * loss U (op z))))
                                                                               (¬Tropic.Good q7 true true (Scale.R.val q43 * Scale.R.val (loss U (op z)))) (@Tropic.Op.ltNot q7 _ _) (@Iff.mp _ _ (@RTrop.lt G _ _) pos)
                                                                               (@Tropic.Step.of_zero q7 _ _ (@Tropic.Step.prod_left q7 q42 _ _ rfl q41))
                                                                             have q46 := Tropic.Step.cmp_link q7 (Scale.v G) q42 q8 (@Scale.R.mod G q43) q45
                                                                             have q65 := Tropic.spot_intro q7 q15 2 (hnatCast l) 19 rfl rfl
                                                                             have q74 := Tropic.Lin.ofGood _ _ true q8 false _ _ q65 (trop_hnatCast l)
                                                                             have q79 := fun (q73 : ¬Tropic.Promo q7 true q8 q3) => have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) q73 :);
                                                                               have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q75 :);
                                                                               have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ q8 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ q65 q8 _
                                                                               (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) rfl))) _ q76 :);
                                                                               (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) _ q77 0 (@Tropic.checked q7 q15 _ 19 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                                             have q80 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q79)
                                                                             have q87 := fun (q1 : ¬q2 ≤ q4) => have q30 := (fun (q27 : Tropic.Good q7 false false q14) => have q29 := (@Iff.mpr (q28 ≤ q10) (Tropic.Good q7 true true q14)
                                                                               (@Tropic.Op.leSub q7 _ q10) (Tropic.Step.of_zero _ _ true q27) :); (q1 (Iff.mpr (@RTrop.le G q2 q4) q29) :) :); have q37 := (fun (q34 : q28 = q10) =>
                                                                               have q35 := (@Iff.mp (q28 = q10) (Tropic.Good q7 false false q14) (@Tropic.Op.eqSub q7 _ q10) q34 :); have q36 := (@Iff.mpr (q28 ≤ q10)
                                                                               (Tropic.Good q7 true true q14) (@Tropic.Op.leSub q7 _ q10) (Tropic.Step.of_zero _ _ true q35) :); (q1 (Iff.mpr (@RTrop.le G q2 q4) q36) :) :);
                                                                               have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q4) (Iff.mpr (@Iff.refl _) q37) :); have q40 := (fun (q33 : ¬Tropic.Cmp q7 (Scale.v G) q8 q14) => @Iff.mp _
                                                                               (¬¬Grow (Scale.v G) 1 (q28 - q10)) (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                               (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q14 19 rfl rfl) (Classical.byContradiction q40) q46 (Tropic.Mag.rootMark q7
                                                                               (Scale.v G)) :); have q50 := (fun (q24 : Tropic.Promo q7 false q14 (hnatCast l - q13)) => have q32 := (Tropic.Step.cmp_link _ q31 _ _
                                                                               (@Tropic.Step.promo_cmp q7 q14 _ _ q24) q30 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q7 q15 _ q31 q14 _
                                                                               (Tropic.spot_intro q7 q15 4 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 8 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q7 q14 _ _ q24) q30
                                                                               (@Tropic.Mag.twoMark q7 _)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 8 _ 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q26 q32 _ q48 (@Tropic.checked q7 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :);
                                                                               have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 8 _ 19 rfl rfl) q50 :); have q57 := (fun (q55 : Tropic.Good q7 true true q14) => q1
                                                                               (@Iff.mpr _ _ (@RTrop.le G q2 q4) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q10) q55)) :); have q59 := (fun (q12 : ¬Tropic.Promo q7 true q14 q11) =>
                                                                               have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 3 q11 19 rfl rfl) q12 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                               (Nat.pow 19 8)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _
                                                                               (Tropic.Lin.ofZero _ _ true q14 _ q23) _ q53 :); (Tropic.Lin.finish q7 q15 true q14 true (Tropic.Pack.spot (Nat.pow 19 4))
                                                                               (@Tropic.spot_intro q7 _ 4 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q54 0
                                                                               (@Tropic.checked q7 q15 _ 19 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q62 := (fun
                                                                               (q9 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q11 19 rfl rfl) _ _
                                                                               (@Tropic.spot_intro q7 _ 0 q8 19 rfl rfl) q9 (Tropic.Step.cmp_link _ q31 _ _ q60 q30) _ (@Tropic.Mag.plus q7 q15 _ _ q47 _ (@Tropic.Mag.weak q7 q15 _ q31 q14 _
                                                                               (Tropic.spot_intro q7 q15 4 q14 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 3 q11 19 rfl rfl) q60 q30 (@Tropic.Mag.twoMark q7 _)))
                                                                               (@Tropic.checked q7 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q64 := (fun (q5 : Tropic.Cmp q7 (Scale.v G) q3 q8) => @Iff.mp _ (¬Tropic.Cmp q7
                                                                               (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q5) (Classical.byContradiction q62) :); have q69 := (fun
                                                                               (q67 : Tropic.Cmp q7 q31 q3 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q15 _ _ q8 _ (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q3 _
                                                                               (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) q64 q46 _ (@Tropic.Mag.weak q7 q15 _ q31 q3 _ (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) q8 _
                                                                               (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q67 (@Tropic.Step.cmp_z q7 _ q3 q8 q64) (@Tropic.Mag.twoMark q7 _)) (@Tropic.checked q7 q15 _ 19 rfl rfl)) :);
                                                                               have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q69 :); have q82 := (fun (q66 : ¬Tropic.Cmp q7 q31 q3
                                                                               (hnatCast l)) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q70 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 19 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q65 q66) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ q3 _
                                                                               (@Tropic.Lin.radd q7 q15 _ _ q65 q8 _ (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) rfl)) _ q71 :);
                                                                               (Tropic.Lin.finish q7 q15 true q3 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) q72 0
                                                                               (@Tropic.checked q7 q15 _ 19 rfl rfl) q80 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) (Tropic.Step.cmp_z _ _ _ _ q64) :);
                                                                               have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ (Tropic.spot_intro q7 q15 0 q8 19 rfl rfl) (mg (LT.lt.le lk)) q83 (Tropic.Mag.rootMark q7 (Scale.v G)) :);
                                                                               have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q3 19 rfl rfl) _ _ q65 (Classical.byContradiction q82) (Tropic.Step.cmp_z _ _ _ _ q64)
                                                                               (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                                                               (@Tropic.spot_intro _ _ 1 q3 19 rfl rfl) q64 q46 _ (Tropic.Mag.plus _ _ _ _ q84 _ q85) (@Tropic.checked q7 q15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :)
                                                                             exact Classical.byContradiction q87)) ?_ ?_ pos hi
    · have : G.res (↑(l+1 : ℕˢ)) ≤ G.res k := by
        have : ((l+1 : ℕˢ) : ℝˢ) ≤ k := hnatCast_le.mpr jk
        (set_option backward.isDefEq.respectTransparency false in
         let q2 : (Hy ℝ) := hnatCast (l + 1)
         let q3 := Scale.res G q2
         let q4 := Scale.res G (hnatCast k)
         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
         let q7 := Scale.R.val q3
         let q8 := Scale.R.val q4
         let q9 := Tropic.Op.sub q6 q7 q8
         let q10 := q2 - q7
         let q11 := Tropic.Step.one q6
         let q12 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Op.sub q6 q2 (hnatCast k))) (Tropic.fork q6 5
           (Tropic.fork q6 4 (fun h => hnatCast k) fun h => q2) (Tropic.fork q6 6 (fun h => q10) (Tropic.fork q6 7 (fun h => hnatCast k - q8) fun h => q11))) }
         have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 17 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
         have q14 := Tropic.spot_intro q6 q12 4 (hnatCast k) 17 rfl rfl
         have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q12 3 _ 17 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) (Tropic.Op.subRow q6 q2 (hnatCast k))
         have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q10 _ (@Tropic.spot_intro q6 q12 6 q10 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q12 2 q7 17 rfl rfl) q2 _
           (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) (@Tropic.Op.subRow q6 q2 q7))) _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 1 q8 17 rfl rfl) _ _ q14
           (@Tropic.Op.subRow q6 _ q8))
         have q18 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
         have q19 := Tropic.spot_intro q6 q12 3 (Tropic.Op.sub q6 q2 (hnatCast k)) 17 rfl rfl
         have q20 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (hnatCast k))) (Tropic.Op.leSub q6 q2 (hnatCast k)) this
         have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q20)
         let q25 := Scale.R.val M - q7
         let q26 := M - q3
         have q28 := fun (q24 : Tropic.Good q6 false false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (q26 * loss U (op z)))) (¬Tropic.Good q6 true true (Scale.R.val q26 * Scale.R.val (loss U (op z))))
           (@Tropic.Op.ltNot q6 _ _) (@Iff.mp _ _ (@RTrop.lt G _ _) pos) (@Tropic.Step.of_zero q6 _ _ (@Tropic.Step.prod_left q6 q25 _ _ rfl q24))
         have q29 := Tropic.Step.cmp_link q6 (Scale.v G) q25 q11 (@Scale.R.mod G q26) q28
         have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzPlus q6 q12 _ q15 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 1 q8 17 rfl rfl) _ _ q14
           (@Tropic.Op.subRow q6 _ q8)))
         let q33 := Tropic.Step.two q6
         have q35 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q12 _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 1 q8 17 rfl rfl) _ _ q14
           (@Tropic.Op.subRow q6 _ q8)))
         have q38 := Tropic.Lin.ofGood _ _ true q9 false _ _ q14 (trop_hnatCast k)
         have q95 := fun (q1 : ¬q3 ≤ q4) => have q42 := (fun (q40 : Tropic.Good q6 false false q9) => have q41 := (@Iff.mpr _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q7 q8) (Tropic.Step.of_zero _ _ true q40) :); (q1 (Iff.mpr
           (@RTrop.le G q3 q4) q41) :) :); have q48 := (fun (q45 : q7 = q8) => have q46 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q7 q8) q45) :); have q47 := (@Iff.mpr _ (Tropic.Good q6 true true q9)
           (Tropic.Op.leSub q6 q7 q8) q46 :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q47) :) :); have q49 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q48) :); have q51 := (fun (q44 : ¬Tropic.Cmp q6
           (Scale.v G) q11 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q7 - q8)) (@Iff.refl _) q49 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) (Classical.byContradiction q51) q29 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q55 := (fun (q39 : Tropic.Promo q6 true q9 (hnatCast k - q8)) =>
           have q43 := (Tropic.Step.cmp_link _ q33 _ _ (@Tropic.Step.promo_cmp q6 q9 _ _ q39) q42 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q6 q12 _ q33 q9 _ (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) _ _
           (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q6 q9 _ _ q39) q42 (@Tropic.Mag.twoMark q6 _)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Ready.mod G k r))) q43 _ q53 (@Tropic.checked q6 q12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :);
           have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q38 (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 17 7))) q56 :); have q60 := (fun (q58 : Tropic.Good q6 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) q58)) :); have q62 := (fun (q34 : ¬Tropic.Promo q6 true q9 q7) =>
           have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q7 17 rfl rfl) q34 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q36 :);
           (Tropic.Lin.finish q6 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))
           (Tropic.Lin.plus _ _ _ _ _ q37 _ q57) 0 (@Tropic.checked q6 q12 _ 17 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q6 q12 2 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) (@Scale.R.mod G q3) (Tropic.Step.cmp_link _ q33 _ _ q63 q42) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q72 := (fun
           (q70 : ¬Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 q8) (@Tropic.Step.sign_cover q6 q9 q70))) :); have q73 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _
           (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) (Classical.byContradiction q72) :); have q86 := (fun (q23 : ¬Tropic.Cmp q6 (Scale.v G) q2 q11) => have q67 := (fun (q32 : Tropic.Cmp q6 q33 q2 q7) =>
           have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 17 rfl rfl) q32 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
           have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) q23 q29 _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) (@Tropic.checked q6 q12 _ 17 rfl rfl) :);
           (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 2 q7 17 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q31)
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q68 :); have q78 := (fun (q76 : Tropic.Good q6 true true q2) => have q77 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (l + 1)) q76 :);
           (Tropic.Step.cmp_z _ _ _ _ q23 q77 :) :); have q80 := (fun (q30 : ¬Tropic.Promo q6 true q2 (hnatCast k - q8)) => have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
           (@Tropic.Lin.ofGood q6 q12 _ q2 _ _ _ q19 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (@Tropic.Lin.ofNotPromo q6 q12 q2 _ _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) q30) :); have q75 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.spot (Nat.pow 17 0)) q73 _ q74 :); (Tropic.Lin.finish q6 q12 true q2 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot
           (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q75) 0 (@Tropic.checked q6 q12 _ 17 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _
           (Classical.byContradiction q80) :); have q82 := (Tropic.Step.cmp_link _ q33 _ _ q81 (Tropic.Step.cmp_z _ _ _ _ q23) :); have q83 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Ready.mod G k r))) q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q6 q12 _ q33 q2 _
           (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 7 _ 17 rfl rfl) q81 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q6 (Scale.v G))) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q2 17 rfl rfl) q23 q29 _ q84 (@Tropic.checked q6 q12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :); have q87 := (Tropic.Op.impApp _ _
           (@Scale.res_approx G q2) (Classical.byContradiction q86) :); have q88 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q11 q10) (@Iff.refl _) q87 :); have q91 := (fun (q22 : Tropic.Promo q6 false q9 q10) =>
           have q89 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) q42 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 6 q10 17 rfl rfl) _ _
           (Tropic.spot_intro q6 q12 8 q11 17 rfl rfl) q88 q89 _ (@Tropic.Mag.plus q6 q12 _ _ q52 _ (@Tropic.Mag.weak q6 q12 _ q33 q9 _ (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) q10 _ (Tropic.spot_intro q6 q12 6 q10 17 rfl rfl)
           (Tropic.Step.promo_cmp _ _ _ _ q22) q42 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (Tropic.spot_intro q6 q12 6 q10 17 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 6)) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q56 :);
           (Tropic.Lin.finish q6 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
              (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
              (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q93) 0
              (@Tropic.checked q6 q12 _ 17 rfl rfl) q60 :)
         exact Classical.byContradiction q95)
      exact this.trans_lt (lt_add_one _)
    · have : G.res (samples k) = 4*G.res k + 4 := by
        unfold samples; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                    let q3 : (Hy ℝ) := 4 * hnatCast k + 4
                                    let q4 := Scale.res G q3
                                    let q5 := 4 * Scale.res G (hnatCast k) + 4
                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                    have q8 := Tropic.Op.scaleMul q7 4 (hnatCast k) (4 * hnatCast k) 1 4 rfl (Tropic.Op.castRow q7 4)
                                    let q9 := Tropic.Step.one q7
                                    let q10 := Scale.R.val q4
                                    let q11 := q3 - q10
                                    let q12 := @Tropic.Op.sub q7 q10 (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (4 * Scale.res G (hnatCast k))) (@Scale.R.val G 4))
                                    let q13 := @Tropic.Basis.mk q7 41 (@Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => 4) (Tropic.fork q7 1 (fun h => q9) fun h => 4 * hnatCast k)) (Tropic.fork q7 3 (fun h => hnatCast k)
                                      (Tropic.fork q7 4 (fun h => q3) fun h => q11))) (@Tropic.fork q7 8 (@Tropic.fork q7 6 (fun h => q12) (@Tropic.fork q7 7 (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                      (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) (Scale.R.val (Scale.res G (hnatCast k)))) (fun h => Scale.R.val (Scale.res G (hnatCast k))))) (@Tropic.fork q7 9 (fun (h : ℕ) => @HAdd.hAdd (NSA.Obj.El
                                      (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (4 * Scale.res G (hnatCast k))) (@Scale.R.val G 4)) (Tropic.fork q7 10 (fun h => q10) fun h => hnatCast k - Scale.R.val
                                      (Scale.res G (hnatCast k))))))
                                    have q14 := Tropic.spot_intro q7 q13 2 (4 * hnatCast k) 41 rfl rfl
                                    have q15 := Tropic.spot_intro q7 q13 3 (hnatCast k) 41 rfl rfl
                                    have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q7 q13 0 4 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) rfl
                                    have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q16)
                                    have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q13 0 4 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) _ _ (Tropic.Op.castRow q7 4)
                                    have q19 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q17)
                                    have q20 := Tropic.Lin.ofGood _ _ true q9 false _ _ q15 (trop_hnatCast k)
                                    have q21 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 3)) q20 4
                                    have q24 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q18) _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _
                                      (Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ q8)) _ q16))
                                    let q26 := Tropic.Step.two q7
                                    have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.rscale q7 q13 _ _ (@Tropic.spot_intro q7 q13 7 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 8 _ 41 rfl rfl) 1 4
                                      (@Tropic.Op.scaleMul q7 _ _ _ 1 4 rfl (Tropic.Op.castRow q7 4)))) _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 7 _ 41 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q13 0 4 41 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 9 _ 41 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 6 q12 41 rfl rfl) _ _
                                      (@Tropic.spot_intro q7 q13 9 _ 41 rfl rfl) q10 _ (@Tropic.spot_intro q7 q13 10 q10 41 rfl rfl) (@Tropic.Op.subRow q7 q10 _)))
                                    have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 10 q10 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) (Tropic.Op.subRow q7 q3 q10)
                                    have q32 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 11 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 8 _ 41 rfl rfl) _ _ q15
                                      (@Tropic.Op.subRow q7 _ _))) 4
                                    have q33 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
                                    have q34 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)
                                    let q42 := Scale.R.val q5
                                    let q48 := Scale.R.val M - Scale.R.val (Scale.res G (hnatCast (l + 1)))
                                    let q49 := M - Scale.res G (hnatCast (l + 1))
                                    have q51 := fun (q47 : Tropic.Good q7 false false q48) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (q49 * loss U (op z)))) (¬Tropic.Good q7 true true
                                      (Scale.R.val q49 * Scale.R.val (loss U (op z)))) (@Tropic.Op.ltNot q7 _ _) (@Iff.mp _ _ (@RTrop.lt G _ _) pos) (@Tropic.Step.of_zero q7 _ _ (@Tropic.Step.prod_left q7 q48 _ _ rfl q47))
                                    have q52 := Tropic.Step.cmp_link q7 (Scale.v G) q48 q9 (@Scale.R.mod G q49) q51
                                    have q84 := fun (q1 : ¬q4 = q5) => have q39 := (fun (q37 : Tropic.Good q7 false false q12) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 q5) (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 q10 _) q37)) :); have q43 := (fun
                                      (q41 : q10 = q42) => q1 (@Iff.mpr _ _ (@RTrop.eq G q4 q5) q41) :); have q44 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q4 q5) (Iff.mpr (@Iff.refl _) q43) :); have q46 := (fun (q40 : ¬Tropic.Cmp q7
                                      (Scale.v G) q9 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q10 - q42)) (@Iff.refl _) q44 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q12 41 rfl rfl) (Classical.byContradiction q46) q52 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q56 := (fun
                                      (q36 : Tropic.Cmp q7 q26 q12 (hnatCast k - Scale.R.val (Scale.res G (hnatCast k)))) => have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q7 q13 _ q26 q12 _
                                      (Tropic.spot_intro q7 q13 6 q12 41 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 11 _ 41 rfl rfl) q36 q39 (@Tropic.Mag.twoMark q7 _)) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (@Tropic.spot_intro q7 q13 11 _ 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Ready.mod G k r)))
                                      (Tropic.Step.cmp_link _ _ _ _ q36 q39) _ q54 (@Tropic.checked q7 q13 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                      (@Tropic.spot_intro q7 q13 11 _ 41 rfl rfl) q56 :); have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 11)) q57 4 :); have q61 := (fun (q29 : ¬Tropic.Cmp q7 q26 q12 q11) =>
                                      have q35 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q13 5 q11 41 rfl rfl) q29 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 41 5))) q35 _ q58 :); (Tropic.Lin.finish q7 q13 false q12 false (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.spot_intro q7 q13 6 q12 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 8)) 4))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 3)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 41 11)) 4))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q59) 0 (@Tropic.checked q7 q13 _ 41 rfl rfl) q39 :) :); have q62 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q61) q39 :); have q64 := (fun (q28 : ¬Tropic.Cmp q7 (Scale.v G) q9 q11) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 5 q11 41 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) q28 q62 _ (@Tropic.Mag.plus q7 q13 _ _ q53 _ (@Tropic.Mag.weak q7 q13 _ q26 q12 _ (Tropic.spot_intro q7 q13 6 q12 41 rfl rfl) q11 _
                                      (Tropic.spot_intro q7 q13 5 q11 41 rfl rfl) (Classical.byContradiction q61) q39 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q13 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q66 := (fun
                                      (q27 : Tropic.Cmp q7 (Scale.v G) q3 q9) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q9 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q27) (Classical.byContradiction q64) :);
                                      have q69 := (fun (q25 : Tropic.Cmp q7 q26 q3 q9) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) q25
                                      (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) _ _
                                      (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) q66 q52 _ q67 (@Tropic.checked q7 q13 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                      (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) q69 :); have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1))) q70 4 :); have q74 := (fun (q72 : Tropic.Cmp q7 q26 q3
                                      (hnatCast k)) => have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) q66 q52 _ (@Tropic.Mag.plus q7 q13 _ _
                                      (@Tropic.Mag.weak q7 q13 _ _ _ _ q15 q9 _ (Tropic.spot_intro q7 q13 1 q9 41 rfl rfl) (@Ready.mod G k r) (@Tropic.Step.cmp_link q7 q26 q3 _ q72 (Tropic.Step.cmp_z _ _ _ _ q66)) (Tropic.Mag.rootMark q7
                                      (Scale.v G))) _ (@Tropic.Mag.weak q7 q13 _ q26 q3 _ (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) _ _ q15 q72 (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q7 (Scale.v G))))
                                      (@Tropic.checked q7 q13 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q74) 4 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q24 _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q75) :); have q78 := (fun (q23 : ¬Tropic.Good q7 true true q3) =>
                                      Tropic.Lin.finish q7 q13 true q3 true (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 3)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
                                      (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1))) 4) (Tropic.Pack.times
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) 4))) q76 0 (@Tropic.checked q7 q13 _ 41 rfl rfl) q23 :); have q80 := (fun (q22 : Tropic.Promo q7 true q9 q3) => Tropic.Step.promo_sign _ _ _ _ q22
                                      (Classical.byContradiction q78) :); have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q13 4 q3 41 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 41 4))) q81 :); (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 41 1)) (@Tropic.spot_intro _ _ 1 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 1)) 4)))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                    (Nat.pow 41 3)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 0)))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 3)) 4) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q82) 3 (@Tropic.checked q7 q13 _ 41 rfl rfl) (Tropic.Step.pos_one q7) :)
                                    exact Classical.byContradiction q84)
      have : 0 ≤ G.res k := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Scale.res G (hnatCast k)
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Tropic.Step.zero q4
                                let q6 := Scale.R.val q2
                                let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                                let q8 := hnatCast k - q6
                                let q9 := Tropic.Step.one q4
                                let q10 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q5)) (Tropic.fork q4 3 (fun h => q8) (Tropic.fork q4 4 (fun h =>
                                  q9) fun h => hnatCast k)) }
                                have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 2 q5 9 rfl rfl) (Tropic.Op.subRow q4 q5 q6)
                                have q12 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                have q13 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q4 q10 2 q5 9 rfl rfl) rfl
                                let q15 := Tropic.Step.two q4
                                have q17 := Tropic.spot_intro q4 q10 5 (hnatCast k) 9 rfl rfl
                                have q18 := Tropic.Lin.ofGood q4 q10 true q6 false (hnatCast k) (Tropic.Pack.spot (Nat.pow 9 5)) q17 (trop_hnatCast k)
                                have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) _ _ q17 (Tropic.Op.subRow q4 (hnatCast k) q6)
                                have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                have q42 := fun (q40 : Tropic.Good q4 false false 4) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 4) (Tropic.Step.of_zero _ _ true q40)
                                have q43 := Tropic.Step.cmp_link q4 (Scale.v G) 4 q9 (@Scale.R.mod G 4) q42
                                have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Ready.mod G k r))
                                have q47 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                have q54 := fun (q1 : ¬0 ≤ q2) => have q24 := (fun (q23 : Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q23) :); have q26 := (fun (q16 : ¬Tropic.Promo q4 true q6 q8) =>
                                  have q19 := (Tropic.Lin.ofNotPromo q4 q10 q6 true q8 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) q16 :); have q20 := (Tropic.Lin.plus q4 q10 true q6 (Tropic.Pack.spot
                                  (Nat.pow 9 5)) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q19 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q21) _ q20 :); (Tropic.Lin.finish q4 q10 true q6 false
                                  (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 1)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) q22 0
                                  (@Tropic.checked q4 q10 _ 9 rfl rfl) q24 :) :); have q27 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26) :); have q30 := (fun (q28 : Tropic.Good q4 false false q6) =>
                                  have q29 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q4 q6 false q28) :); (q1 q29 :) :); have q35 := (fun (q32 : @Eq (NSA.Obj.El (fixed ℝ))
                                  (@Scale.R.val G 0) q6) => have q33 := (Tropic.Step.of_zero q4 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q6) q32) :); have q34 := (@Iff.mpr _ (Tropic.Good q4 true false q6) (@RTrop.le G 0 q2) q33 :);
                                  (q1 q34 :) :); have q36 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q35) :); have q38 := (fun (q31 : ¬Tropic.Cmp q4 (Scale.v G) q9 q7) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q7)
                                  (@Iff.refl _) q36 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 4 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl)
                                  (Classical.byContradiction q38) q43 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q49 := (fun (q14 : Tropic.Cmp q4 q15 q7 q6) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q4 q10 _ _
                                  (@Tropic.Mag.weak q4 q10 _ q15 q6 _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q8 _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) q27 q30 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q15 q7 _
                                  (Tropic.spot_intro q4 q10 0 q7 9 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q14 (@Tropic.Step.cmp_link q4 _ q9 q7 (Classical.byContradiction q38) q43) (@Tropic.Mag.twoMark q4 _))) :);
                                  have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 4 q9 9 rfl rfl) q46 (Tropic.Step.cmp_link _ q15 _ _ q27 q30) _ q45 q47 :);
                                  (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 1 q6 9 rfl rfl) q49 :); have q51 := (@Tropic.Lin.plus.{0} q4 q10 false q7 (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 9 2))) q13 (Tropic.Pack.spot (Nat.pow 9 1)) q50 :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q43 :);
                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q51) 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) q52 :)
                                exact Classical.byContradiction q54)
      unfold M
      linarith
  · change Legal (fun y (h : live y) =>
      (M - G.res' (ifst y : ℕˢ) (mg h.1))*loss U (op (isnd y)))
    exact fun I =>
            plot_fun fun J r x a =>
              plot_fun fun J_1 r x_1 a =>
                Plot.app
                  (Plot.app (Scale.legal_mul J_1)
                    (Plot.app (Plot.app (Scale.legal_sub J_1) (legal_auto M J_1))
                      (Plot.app
                        (Plot.app (Scale.legal_res' J_1)
                          (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
                              (legal_auto Transfer.Prog.empty J_1)
                              (Transfer.Prog.plot_read
                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                                (fun ρ => ρ.2.1)
                                (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                  (fun ρ => ρ.1.2 × ρ.2)
                                  (legal_auto
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                      (GermKit.U.standard Type)
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                        Transfer.Prog.empty (fixed ℕ))
                                      S)
                                    J_1)
                                  (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                    (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))
                        (plot_proof fun i => mg (x_1 i).left))))
                  (Plot.app (Plot.app (Plot.app (legal_loss J_1) (legal_auto X J_1)) (legal_auto U J_1))
                    (Plot.app (lop J_1)
                      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                        (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                          (legal_auto
                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                              (GermKit.U.standard Type)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                Transfer.Prog.empty (fixed ℕ))
                              S)
                            J_1)
                          (Plot.app (Plot.asLegal ‹Plot x› J_1)
                            (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))

end OAI.NumberTheory.RankCircuits.HX.Dense.Polar
