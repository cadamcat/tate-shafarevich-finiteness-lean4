-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Function
set_option synthInstance.maxSize 512

variable {I J : Obj}

/-- Jointly legal surjective parametrization on a fixed nonempty token. -/
def Covered (α : I → Type u) {S : Space} [∀ i, Law (α i) S] : Prop :=
  ∃ D : Probe, Nonempty D ∧ ∃ e : ∀ i, D → α i, Legal e ∧ ∀ i, Surjective (e i)

namespace Covered

variable {α : I → Type u} {β : I → Type v} {S T : Space}
variable [∀ i, Law (α i) S] [∀ i, Law (β i) T]

theorem nonempty (ha : Covered α) (i : I) : Nonempty (α i) :=
  let ⟨_,ne,e,_,_⟩ := ha
  ne.map (e i)

theorem section_exists (ha : Covered α) : ∃ x : ∀ i, α i, Legal x :=
  let ⟨_,ne,e,_,_⟩ := ha
  ⟨fun i => e i ne.some, by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (‹Legal e› J) ‹Plot x›) (legal_auto (Nonempty.some ne) J)⟩

theorem legal_all (ha : Covered α) (i : I) (x : α i) : Legal x := by
  obtain ⟨D,_,e,_,s⟩ := ha
  obtain ⟨d,rfl⟩ := s i x
  exact fun I_1 => Plot.app (Plot.app (‹Legal e› I_1) (legal_auto i I_1)) (legal_auto d I_1)

theorem reindex (ha : Covered α) (r : J → I) (lr : Legal r) :
    Covered (fun j => α (r j)) :=
  let ⟨D,ne,e,_,s⟩ := ha
  ⟨D,ne,fun j => e (r j),by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (‹Legal e› J_1) (Plot.app (lr J_1) ‹Plot x›),fun j => s (r j)⟩

theorem image (ha : Covered α) (f : ∀ i, α i → β i) (lf : Legal f)
    (sf : ∀ i, Surjective (f i)) : Covered β :=
  let ⟨D,ne,e,_,s⟩ := ha
  ⟨D,ne,fun i d => f i (e i d),by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (lf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
                                    (Plot.app (‹Legal e› J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›),fun i => (sf i).comp (s i)⟩

theorem prod (ha : Covered α) (hb : Covered β) :
    Covered (fun i => α i × β i) := by
  obtain ⟨D,⟨d⟩,e,_,s⟩ := ha
  obtain ⟨D',⟨d'⟩,e',_,s'⟩ := hb
  refine ⟨⟨D ×ᵢ D',inferInstance⟩,⟨ipair d d'⟩,fun i x => (e i (ifst x), e' i (isnd x)),by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_pair (Plot.app (Plot.app (‹Legal e› J_1) (Plot.app
                                                                                             (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read
                                                                                             ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                                                                             ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3)
                                                                                             (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                                                             (Type 3)) Transfer.Prog.empty ↑D) ↑D') J_1) ‹Plot x_1›))) (Plot.app (Plot.app (‹Legal e'› J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                                             (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                                                                             (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                                                             (Type 3)) Transfer.Prog.empty ↑D) ↑D') J_1) ‹Plot x_1›))), ?_⟩
  rintro i ⟨a,b⟩
  obtain ⟨x,rfl⟩ := s i a
  obtain ⟨y,rfl⟩ := s' i b
  exact ⟨ipair x y, by simp⟩

theorem of_probe [Testable I] (h : ∀ (P : Probe) (r : P ⟶ᵢ I),
    Covered (fun i => α (r i))) : Covered α := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := I)
  exact Eq.mp (congrArg (fun g : I → I => Covered (fun i => α (g i))) (funext e))
    ((h P r).reindex (fun i => s i) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_ieval_const s J) ‹Plot x›))

theorem internal (I J : Obj) [Testable J] (ne : Nonempty J) :
    Covered (fun _ : I => Obj.El J) := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := J)
  exact ⟨P,⟨s ne.some⟩,fun _ d => r d,by exact fun I_1 => plot_fun fun J_1 r_1 x a => plot_fun fun J_2 r_2 x a => Plot.app (legal_ieval_const r J_2) ‹Plot x›,fun _ j => ⟨_,e j⟩⟩

theorem of_token (D : Obj) [Testable D] (ne : Nonempty D)
    (f : ∀ i, D → α i) (lf : Legal f) (sf : ∀ i, Surjective (f i)) :
    Covered α :=
  (internal I D ne).image f lf sf

/-! ## Optimization -/

open Growth

theorem exists_tiny_pos (G : Scale) : ∃ x, G.Tiny x ∧ 0 < x := by
  have p := G.two_le
  have hp : 0 < (G.v ^ idx)⁻¹ := by (suffices q0 : ∀ (capture : ℝ), Nat.cast (nat_lit 2) ≤ capture → ∀ (capture_1 : ℕ), OfNat.ofNat (nat_lit 0) < (capture ^ capture_1)⁻¹ from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q13 := @instInvHy._proof_1 ℝ Real.instInv (Scale.v G ^ idx)
                                        have q14 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (Scale.v G) idx
                                        have q27 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ
                                          (Nat.cast 2)) :); have q25 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Scale.v G) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.v G) _ q2 q5 q3 :);
                                          have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q24 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Nat.cast 2 ≤ q2 (q8.run i)) =>
                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q22 := (fun
                                          (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q8.stage idx q10) => have q15 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q10 (@Transfer.Prog.models_push _
                                          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8)) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.v G ^ idx) _
                                          (fun i => q2 (q8.run i) ^ q10 i) (@Transfer.Prog.models_empty q8.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((Scale.v G ^ idx)⁻¹) _ (fun i => (q2
                                          (q8.run i) ^ q10 i)⁻¹) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) =>
                                          q0 _ (q9 q19) (q10 q19) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q22 :) :);
                                          (Transfer.dischargeProof _ _ _ p _ q7 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q25 :)
                                        exact Transfer.doneClose _ _ q27); clear p; intro capture p capture); positivity
  refine ⟨_,Scale.tiny_iff.mpr fun n => ?_,hp⟩
  rw [abs_of_pos hp]
  have h := (atIndex_idx (n < ·)).mpr (ShelfModel.idx_ge (fun _ => n+1))
  (suffices q0 : ∀ (capture : ℝ), Nat.cast (nat_lit 2) ≤ capture → ∀ (capture_1 : ℕ), n < capture_1 → (capture ^ capture_1)⁻¹ < (capture ^ n)⁻¹ from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q14 := @instInvHy._proof_1 ℝ Real.instInv (Scale.v G ^ idx)
      have q15 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (Scale.v G) idx
      have q20 := @instInvHy._proof_1 ℝ Real.instInv (Scale.v G ^ n)
      have q21 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n (Scale.v G)
      have q35 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q33 := (fun
        (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Scale.v G) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.v G) _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :);
        have q32 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Nat.cast 2 ≤ q2 (q8.run i)) => have q30 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q8.stage idx q10) => have q28 := (fun (q12 : Reidx q8.stage)
        (q13 : ∀ (i : ShelfModel.Sample), n < q10 (q12.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.v G) _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
        (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ idx _ (fun i => q10 (q12.run i)) q16 (Rep.reidx q11 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (Scale.v G ^ idx) _ (fun i => q2 (q8.run (q12.run i)) ^ q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q17) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        ((Scale.v G ^ idx)⁻¹) _ (fun i => (q2 (q8.run (q12.run i)) ^ q10 (q12.run i))⁻¹) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (Scale.v G ^ n) _ (fun i => q2 (q8.run (q12.run i)) ^ n) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        ((Scale.v G ^ n)⁻¹) _ (fun i => (q2 (q8.run (q12.run i)) ^ n)⁻¹) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q22) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q26 := (fun
        (q25 : ShelfModel.Sample) => q0 _ (q9 (q12.run q25)) _ (q13 q25) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.dischargeProof _ _ _ h _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q10 (@Transfer.Prog.models_empty _) q11)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q30 :) :);
        (Transfer.dischargeProof _ _ _ p _ q7 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q33 :)
      exact Transfer.doneClose _ _ q35); clear p h; intro capture p capture h)
  exact inv_strictAnti₀ (by positivity)
    (pow_lt_pow_right₀ (lt_of_lt_of_le (by norm_num) p) h)

variable {G : Scale}

private theorem internal_min {I D : Probe} (ne : Nonempty D)
    (f : I → D → G.R) (hf : Legal f) :
    ∃ t : I ⟶ᵢ D, ∀ i d, f i (t i) ≤ f i d := by
  obtain ⟨x,hx⟩ := (show Legal (fun p : I ×ᵢ D => f (ifst p) (isnd p)) by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hf J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × ρ.1.2 × ρ.2) (fun ρ =>
                                                                            ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                                                                            ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard
                                                                            (Type 3)) Transfer.Prog.empty ↑I) ↑D) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
    (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑I) ↑D) J) ‹Plot x›))).approxRes
  have h i d : x (ipair i d) =ₐ[G.v] (f i d).val := by simpa using hx (ipair i d)
  obtain ⟨ε,e,p⟩ := exists_tiny_pos G
  have b i d : -ε⁻¹ ≤ x (ipair i d) := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := ieval x (ipair i d)
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Tropic.Step.one q4
                                           let q6 := q2 - Scale.R.val (f i d)
                                           have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q6) (@Iff.refl _) (h i d)
                                           let q9 := Tropic.Step.zero q4
                                           let q10 := Tropic.Op.sub q4 (-ε⁻¹) q2
                                           let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => ε) fun h => ε⁻¹)) (Tropic.fork q4 5
                                             (Tropic.fork q4 4 (fun h => -ε⁻¹) fun h => q9) (Tropic.fork q4 6 (fun h => q10) (Tropic.fork q4 7 (fun h => q2) fun h => Scale.R.val (f i d)))) }
                                           have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 (-ε⁻¹) 15 rfl rfl)
                                             (Tropic.Op.subRow q4 (-ε⁻¹) q2)
                                           have q13 := Tropic.spot_intro q4 q11 8 (Scale.R.val (f i d)) 15 rfl rfl
                                           have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q6 15 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q4 q11 7 q2 15 rfl rfl) (Tropic.Op.subRow q4 q2 (Scale.R.val (f i d)))
                                           have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                           have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _
                                             (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) (@Tropic.Op.negRow q4 _))) _ q15
                                           have q17 := Tropic.Lin.ofZero q4 q11 true (ε⁻¹) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 15 7))))))) q16
                                           have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q9)
                                           have q19 := @Tropic.Lin.ofGood.{0} q4 q11 true (ε⁻¹) true q9 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q4 q11 5 q9 15 rfl rfl) q18
                                           have q20 := Tropic.Lin.plus q4 q11 true (ε⁻¹) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 15 7))))))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q19
                                           have q30 := fun (q26 : Tropic.Good q4 false false ε) => have q27 := (Iff.mpr (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl false false) q26 :); have q28 := (Iff.mp (Tropic.Step.inv_good q4 ε
                                             (ε⁻¹) rfl true true) (Tropic.Step.of_zero q4 (ε⁻¹) true q27) :); (@Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 q9 ε) p q28 :)
                                           have q31 := Tropic.Mag.ofOne q4 q11 (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q11 1 q5 15 rfl rfl)
                                           have q32 := Tropic.Mag.negUnit q4 q11 (Tropic.Pack.spot (Nat.pow 15 1)) q31
                                           have q33 := Tropic.Mag.ofUnit q4 q11 (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q32
                                           have q34 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 2 ε 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 (ε⁻¹) 15 rfl rfl) rfl q30
                                           have q35 := Tropic.Mag.times _ _ _ _ q33 2
                                           have q36 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q34
                                           have q39 := fun (q37 : Tropic.Good q4 false false ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 q9 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl true true)
                                             (@Tropic.Step.of_zero q4 _ _ q37))
                                           let q40 := Tropic.Step.two q4
                                           have q45 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) e
                                           have q46 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 15 3))))))) 15 rfl rfl
                                           have q48 := fun (q25 : Tropic.Promo q4 false ε⁻¹ (Scale.R.val (f i d))) => have q41 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) q39 :);
                                             have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (Tropic.spot_intro q4 q11 1 q5 15 rfl rfl) (@Scale.R.mod G (f i d)) q41 (Tropic.Mag.rootMark q4 (Scale.v G)) :);
                                             have q43 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q11 3 (ε⁻¹) 15 rfl rfl) _ _ q13 (Tropic.Step.promo_cmp _ _ _ _ q25) q39 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                             have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (Tropic.spot_intro q4 q11 2 ε 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 15 rfl rfl) q45 q30 _ q44 q46 :); (Tropic.Mag.finish _ _ q47 :)
                                           have q49 := Tropic.Lin.ofNotPromo q4 q11 (ε⁻¹) false (Scale.R.val (f i d)) (Tropic.Pack.spot (Nat.pow 15 8)) q13 q48
                                           have q55 := fun (q53 : Tropic.Good q4 true true ε⁻¹) => @Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 q9 ε) p (@Iff.mp _ _ (Tropic.Step.inv_good q4 ε (ε⁻¹) rfl true true) q53)
                                           have q60 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 15 3))))))) 15 rfl rfl
                                           have q62 := fun (q1 : ¬-ε⁻¹ ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q4 true false q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 q10 q21)) :);
                                             have q24 := (Tropic.Lin.ofGood q4 q11 true (ε⁻¹) false q10 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q11 6 q10 15 rfl rfl) (Classical.byContradiction q23) :); have q57 := (fun
                                             (q8 : ¬Tropic.Promo q4 false ε⁻¹ q6) => have q50 := (Tropic.Lin.ofNotPromo q4 q11 (ε⁻¹) false q6 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q11 0 q6 15 rfl rfl) q8 :);
                                             have q51 := (Tropic.Lin.plus q4 q11 true (ε⁻¹) (Tropic.Pack.spot (Nat.pow 15 8)) q49 (Tropic.Pack.spot (Nat.pow 15 0)) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                             (Nat.pow 15 6)) q24 _ q51 :); (Tropic.Lin.finish q4 q11 true (ε⁻¹) true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 0)))))
                                             (Tropic.Lin.plus _ _ _ _ _ q20 _ q52) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :);
                                             have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.strong q4 q11 _ _ ε _ (Tropic.spot_intro q4 q11 2 ε 15 rfl rfl) q5 _
                                             (Tropic.spot_intro q4 q11 1 q5 15 rfl rfl) q45 q30) _ (@Tropic.Mag.weak q4 q11 _ q40 _ _ (Tropic.spot_intro q4 q11 3 (ε⁻¹) 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 0 q6 15 rfl rfl) q58 q39
                                             (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q5 15 rfl rfl) q7
                                             (Tropic.Step.cmp_link _ q40 _ _ q58 q39) _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                           exact Classical.byContradiction q62)
  have sel i : ∃ d, ∀ z, x (ipair i d) ≤ x (ipair i z) + ε := by
    (suffices q0 : ∀ (capture : Type 3), Nonempty capture → ∀ (ε : ℝ), 0 < ε → ∀ (capture_1 : Type 3) (x : capture_1 × capture → ℝ), (∀ (i : capture_1) (d : capture), -ε⁻¹ ≤ x (i, d)) → ∀ (i : capture_1), ∃ d, ∀ (z : capture), x (i, d) ≤ x
       (i, z) + ε from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type 3)
        let q9 := fixed ℝ
        let q20 := ProdObj I.obj D.obj
        let q27 := Arr q20 q9
        let q53 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type 3) q4 Transfer.Prog.empty q20) q9) x
        have q120 := fun (q1 : ShelfModel.Stage) => have q118 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 D.obj q2) => have q116 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ 0) :); have q114 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q5.stage ε q7) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ ε _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q113 := (fun (q13 : Reidx q5.stage)
          (q14 : ∀ (i : ShelfModel.Sample), 0 < q7 (q13.run i)) => have q111 := (fun (q15 : ShelfModel.Sample → Type 3) (q16 : Rep q13.stage I.obj q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q15
          (@Transfer.Prog.models_empty q13.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ D.obj _ (fun i => q2 (q5.run (q13.run i))) q17 (Rep.reidx (Rep.reidx q3 q5) q13) :);
          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q20 _ (fun i => q15 i × q2 (q5.run (q13.run i)))
          (@Transfer.Prog.models_empty q13.stage) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q21 (@Transfer.tr_std q13.stage Type ℝ) :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q110 := (fun (q24 : Reidx q13.stage) (q25 : (i : ShelfModel.Sample) → q15 (q24.run i) × q2 (q5.run (q13.run (q24.run i))) → ℝ)
          (q26 : Rep q24.stage x q25) => have q60 := (fun (q28 : Obj.El I.obj) (q29 : Reidx q24.stage) (q30 : (i : ShelfModel.Sample) → q15 (q24.run (q29.run i))) (q31 : Rep q29.stage q28 q30) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q13) q24) q29 :); have q58 := (fun (q33 : Obj.El D.obj) (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q24.run (q29.run (q34.run i)))))) (q36 : Rep q34.stage q33 q35) =>
          have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q24) q29) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ ε _ (fun i => q7 (q13.run (q24.run (q29.run (q34.run i)))))
          (@Transfer.Prog.models_empty q34.stage) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv ε) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ε⁻¹) _ (fun i => (q7
          (q13.run (q24.run (q29.run (q34.run i)))))⁻¹) (@Transfer.Prog.models_empty q34.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg (ε⁻¹)) _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (-ε⁻¹) _ (fun i => -(q7 (q13.run (q24.run (q29.run (q34.run i)))))⁻¹) (@Transfer.Prog.models_empty q34.stage) q41 :); have q43 := (Rep.reidx (Rep.reidx
          (Rep.reidx q16 q24) q29) q34 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q15 (q24.run (q29.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ D.obj _ (fun i => q2 (q5.run (q13.run (q24.run (q29.run (q34.run i)))))) q44 (@Rep.reidx _ q4 _ D.obj _ q32 q34) :); have q46 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q20 _ (fun i => q15 (q24.run (q29.run (q34.run i))) × q2 (q5.run (q13.run (q24.run (q29.run (q34.run i))))))
          (@Transfer.Prog.models_empty q34.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q47 (@Transfer.tr_std q34.stage Type ℝ) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ x _ (fun i => q25 (q29.run (q34.run i))) q48 (@Rep.reidx _ q27 _ x _ (@Rep.reidx _ q27 _ x q25 q26 q29) q34) :); have q50 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2) I.obj _ q28 _ (fun i => q30 (q34.run i)) q45 (Rep.reidx q31 q34) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.obj _ q33 _ q35 q50 q36 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 I.obj D.obj q28 q33) _ q51 :); have q54 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q20 q53 (ipair q28 q33) (fun i =>
          ⟨⟨⟨PUnit.unit, q15 (q24.run (q29.run (q34.run i))) × q2 (q5.run (q13.run (q24.run (q29.run (q34.run i)))))⟩, ℝ⟩, q25 (q29.run (q34.run i))⟩) (fun i => (q30 (q34.run i), q35 i)) q49 q52 :);
          have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q9 x (ipair q28 q33)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval x (ipair q28 q33)) _ (fun i => q25 (q29.run (q34.run i)) (q30
          (q34.run i), q35 i)) q42 q55 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :) :); (@Transfer.tr_all q29.stage D.obj (fun i => q2 (q5.run (q13.run (q24.run (q29.run i))))) (fun d => -ε⁻¹ ≤ ieval x (ipair q28 d))
          (fun i d => -(q7 (q13.run (q24.run (q29.run i))))⁻¹ ≤ q25 (q29.run i) (q30 i, d)) q32 q58 :) :); have q61 := (Transfer.tr_all _ _ (fun i => ∀ (d : Obj.El D.obj), -ε⁻¹ ≤ ieval x (ipair i d)) (fun i i_1 => ∀ (d : q2 (q5.run (q13.run
          (q24.run i)))), -(q7 (q13.run (q24.run i)))⁻¹ ≤ q25 i (i_1, d)) (Rep.reidx q16 q24) q60 :); have q109 := (fun (q62 : Reidx q24.stage) (q63 : ∀ (i : ShelfModel.Sample) (i_1 : q15 (q24.run (q62.run i))) (d : q2 (q5.run (q13.run
          (q24.run (q62.run i))))), -(q7 (q13.run (q24.run (q62.run i))))⁻¹ ≤ q25 (q62.run i) (i_1, d)) => have q107 := (fun (q64 : Reidx q62.stage) (q65 : (i : ShelfModel.Sample) → q15 (q24.run (q62.run (q64.run i))))
          (q66 : Rep q64.stage i q65) => have q101 := (fun (q67 : Obj.El D.obj) (q68 : Reidx q64.stage) (q69 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q24.run (q62.run (q64.run (q68.run i))))))) (q70 : Rep q68.stage q67 q69) =>
          have q99 := (fun (q71 : Obj.El D.obj) (q72 : Reidx q68.stage) (q73 : (i : ShelfModel.Sample) → q2 (q5.run (q13.run (q24.run (q62.run (q64.run (q68.run (q72.run i)))))))) (q74 : Rep q72.stage q71 q73) =>
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q15 (q24.run (q62.run (q64.run (q68.run (q72.run i)))))) (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ I.obj _
          (@Rep.reidx _ q4 _ I.obj _ (@Rep.reidx _ q4 _ I.obj _ (Rep.reidx (Rep.reidx q16 q24) q62) q64) q68) q72) :); have q76 := (Rep.reidx (@Rep.reidx _ q4 _ D.obj _ (@Rep.reidx _ q4 _ D.obj _ (@Rep.reidx _ q4 _ D.obj _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q13) q24) q62) q64) q68) q72 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ D.obj _ (fun i => q2 (q5.run (q13.run (q24.run (q62.run (q64.run (q68.run (q72.run i)))))))) q75 q76 :);
          have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q20 _ (fun i => q15 (q24.run (q62.run (q64.run (q68.run (q72.run i))))) × q2 (q5.run
          (q13.run (q24.run (q62.run (q64.run (q68.run (q72.run i)))))))) (@Transfer.Prog.models_empty q72.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q79
          (@Transfer.tr_std q72.stage Type ℝ) :); have q81 := (Rep.reidx (@Rep.reidx _ q27 _ x _ (@Rep.reidx _ q27 _ x _ (@Rep.reidx _ q27 _ x q25 q26 q62) q64) q68) q72 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q27 _ x _ (fun i => q25 (q62.run (q64.run (q68.run (q72.run i))))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ i _ (fun i => q65 (q68.run (q72.run i))) q77 (@Rep.reidx _ _ _ i _
          (@Rep.reidx _ _ _ i q65 q66 q68) q72) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.obj _ q67 _ (fun i => q69 (q72.run i)) q83 (Rep.reidx q70 q72) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 I.obj D.obj i q67) _ q84 :); have q86 := (@Transfer.Prog.models_push q72.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q20 q53 (ipair i q67) (fun i => ⟨⟨⟨PUnit.unit, q15
          (q24.run (q62.run (q64.run (q68.run (q72.run i))))) × q2 (q5.run (q13.run (q24.run (q62.run (q64.run (q68.run (q72.run i)))))))⟩, ℝ⟩, q25 (q62.run (q64.run (q68.run (q72.run i))))⟩) (fun i => (q65 (q68.run (q72.run i)), q69
          (q72.run i))) q82 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q9 x (ipair i q67)) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval x (ipair i q67)) _ (fun i => q25 (q62.run
          (q64.run (q68.run (q72.run i)))) (q65 (q68.run (q72.run i)), q69 (q72.run i))) (@Transfer.Prog.models_empty q72.stage) q87 :); have q89 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval x (ipair i q71)) ε :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.obj _ q71 _ q73 q83 q74 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I.obj D.obj i q71) _ q90 :); have q92 := (@Transfer.Prog.models_push q72.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q20 q53 (ipair i q71) (fun i => ⟨⟨⟨PUnit.unit, q15 (q24.run (q62.run (q64.run (q68.run (q72.run i))))) × q2 (q5.run (q13.run (q24.run (q62.run
          (q64.run (q68.run (q72.run i)))))))⟩, ℝ⟩, q25 (q62.run (q64.run (q68.run (q72.run i))))⟩) (fun i => (q65 (q68.run (q72.run i)), q73 i)) q82 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q9 x
          (ipair i q71)) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval x (ipair i q71)) _ (fun i => q25 (q62.run (q64.run (q68.run (q72.run i)))) (q65 (q68.run (q72.run i)), q73 i))
          (@Transfer.Prog.models_empty q72.stage) q93 :); have q95 := (Rep.reidx (@Rep.reidx _ q9 _ ε _ (@Rep.reidx _ q9 _ ε _ (@Rep.reidx _ q9 _ ε _ (Rep.reidx (Rep.reidx q8 q13) q24) q62) q64) q68) q72 :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ ε _ (fun i => q7 (q13.run (q24.run (q62.run (q64.run (q68.run (q72.run i))))))) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (ieval x
          (ipair i q71) + ε) _ (fun i => q25 (q62.run (q64.run (q68.run (q72.run i)))) (q65 (q68.run (q72.run i)), q73 i) + q7 (q13.run (q24.run (q62.run (q64.run (q68.run (q72.run i))))))) q88
          (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q96) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q97 :) :); (@Transfer.tr_all q68.stage D.obj (fun i => q2 (q5.run (q13.run (q24.run (q62.run (q64.run (q68.run i)))))))
          (fun z => ieval x (ipair i q67) ≤ ieval x (ipair i z) + ε) (fun i z => q25 (q62.run (q64.run (q68.run i))) (q65 (q68.run i), q69 i) ≤ q25 (q62.run (q64.run (q68.run i))) (q65 (q68.run i), z) + q7 (q13.run (q24.run (q62.run
          (q64.run (q68.run i)))))) (@Rep.reidx _ q4 _ D.obj _ (@Rep.reidx _ q4 _ D.obj _ (@Rep.reidx _ q4 _ D.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q24) q62) q64) q68) q99 :) :); have q102 := (Transfer.tr_ex _ _ (fun d =>
          ∀ (z : Obj.El D.obj), ieval x (ipair i d) ≤ ieval x (ipair i z) + ε) (fun i d => ∀ (z : q2 (q5.run (q13.run (q24.run (q62.run (q64.run i)))))), q25 (q62.run (q64.run i)) (q65 i, d) ≤ q25 (q62.run (q64.run i)) (q65 i, z) + q7
          (q13.run (q24.run (q62.run (q64.run i))))) (@Rep.reidx _ q4 _ D.obj _ (@Rep.reidx _ q4 _ D.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q24) q62) q64) q101 :); have q105 := (fun (q103 : ShelfModel.Sample) => q0 _ (q6
          (q13.run (q24.run (q62.run (q64.run q103))))) _ (q14 (q24.run (q62.run (q64.run q103)))) _ _ (q63 (q64.run q103)) (q65 q103) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q102 q105) :) :); (Transfer.discharge _ _ _ _ _
          (Rep.reidx (Rep.reidx q16 q24) q62) q107 :) :); (Transfer.dischargeProof _ _ _ b _ q61 q109 :) :); (Transfer.discharge _ _ q27 _ _ q23 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 4)
          (Type 3)) q111 :) :); (Transfer.dischargeProof _ _ _ p _ q12 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℝ) q114 :) :); (Transfer.dischargeProof _ _ _ ne _
          (Transfer.tr_nonempty _ _ q3) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q118 :)
        exact Transfer.doneClose _ _ q120); clear ne x hx h ε e p b i; intro capture ne ε p capture x b i)
    obtain ⟨d,hd⟩ := exists_lt_of_ciInf_lt
      (show (⨅ d, x (i,d)) < _ from lt_add_of_pos_right _ p)
    exact ⟨d,fun z => hd.le.trans (by
      gcongr
      apply ciInf_le _ z
      exact ⟨_, by rintro _ ⟨d,rfl⟩; exact b i d⟩)⟩
  obtain ⟨t,ht⟩ : ∃ t : I ⟶ᵢ D, ∀ i z, x (ipair i (t i)) ≤ x (ipair i z) + ε := by
    (suffices q0 : ∀ (capture capture_1 : Type 3) (x : capture × capture_1 → ℝ) (ε : ℝ), (∀ (i : capture), ∃ (d : capture_1), ∀ (z : capture_1), x (i, d) ≤ x (i, z) + ε) → ∃ (t : capture → capture_1), ∀ (i : capture) (z : capture_1), x
       (i, t i) ≤ x (i, z) + ε from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard (Type 3)
        let q10 := ProdObj I.obj D.obj
        let q12 := fixed ℝ
        let q18 := Arr q10 q12
        let q44 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type) (fun ρ => ρ.1.2 → ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type 3) q4 Transfer.Prog.empty q10) q12) x
        have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I.obj q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q121 := (fun (q5 : ShelfModel.Sample → Type 3) (q6 : Rep q1 D.obj q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ D.obj _ q5 q7 q6 :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q10 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q9 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q11 (@Transfer.tr_std q1 Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
          have q120 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) × q5 (q15.run i) → ℝ) (q17 : Rep q15.stage x q16) => have q118 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q15.stage ε q19) =>
          have q62 := (fun (q21 : Obj.El I.obj) (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → q2 (q15.run (q22.run i))) (q24 : Rep q22.stage q21 q23) => have q60 := (fun (q25 : Obj.El D.obj) (q26 : Reidx q22.stage)
          (q27 : (i : ShelfModel.Sample) → q5 (q15.run (q22.run (q26.run i)))) (q28 : Rep q26.stage q25 q27) => have q58 := (fun (q29 : Obj.El D.obj) (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → q5 (q15.run (q22.run (q26.run
          (q30.run i))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q22) q26) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q15.run
          (q22.run (q26.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q22) q26) q30 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
          Type 3) q4 _ D.obj _ (fun i => q5 (q15.run (q22.run (q26.run (q30.run i))))) q34 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          Type 3) q4 _ q10 _ (fun i => q2 (q15.run (q22.run (q26.run (q30.run i)))) × q5 (q15.run (q22.run (q26.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q38 (@Transfer.tr_std q30.stage Type ℝ) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ x _ (fun i => q16 (q22.run (q26.run (q30.run i)))) q39
          (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q22) q26) q30) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ q21 _ (fun i => q23 (q26.run (q30.run i))) q36 (Rep.reidx
          (Rep.reidx q24 q26) q30) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.obj _ q25 _ (fun i => q27 (q30.run i)) q41 (Rep.reidx q28 q30) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 I.obj D.obj q21 q25) _ q42 :); have q45 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q10 q44 (ipair q21 q25) (fun i => ⟨⟨⟨PUnit.unit, q2
          (q15.run (q22.run (q26.run (q30.run i)))) × q5 (q15.run (q22.run (q26.run (q30.run i))))⟩, ℝ⟩, q16 (q22.run (q26.run (q30.run i)))⟩) (fun i => (q23 (q26.run (q30.run i)), q27 (q30.run i))) q40 q43 :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 q12 x (ipair q21 q25)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ieval x (ipair q21 q25)) _ (fun i => q16 (q22.run (q26.run
          (q30.run i))) (q23 (q26.run (q30.run i)), q27 (q30.run i))) (@Transfer.Prog.models_empty q30.stage) q46 :); have q48 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval x (ipair q21 q29)) ε :); have q49 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2) D.obj _ q29 _ q31 q41 q32 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I.obj D.obj q21 q29) _ q49 :); have q51 := (@Transfer.Prog.models_push q30.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q10 q44 (ipair q21 q29) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q22.run (q26.run (q30.run i)))) × q5 (q15.run (q22.run (q26.run
          (q30.run i))))⟩, ℝ⟩, q16 (q22.run (q26.run (q30.run i)))⟩) (fun i => (q23 (q26.run (q30.run i)), q31 i)) q40 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 q12 x (ipair q21 q29)) _ q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ieval x (ipair q21 q29)) _ (fun i => q16 (q22.run (q26.run (q30.run i))) (q23 (q26.run (q30.run i)), q31 i)) (@Transfer.Prog.models_empty q30.stage) q52 :);
          have q54 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q22) q26) q30 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ ε _ (fun i => q19 (q22.run (q26.run (q30.run i)))) q53 q54 :); have q56 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q12 _ (ieval x (ipair q21 q29) + ε) _ (fun i => q16 (q22.run (q26.run (q30.run i))) (q23 (q26.run (q30.run i)), q31 i) + q19 (q22.run (q26.run (q30.run i)))) q47 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q55) :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q56 :) :); (@Transfer.tr_all q26.stage D.obj (fun i => q5 (q15.run (q22.run (q26.run i)))) (fun z => ieval x (ipair q21 q25) ≤ ieval x (ipair q21 z) + ε) (fun i z => q16
          (q22.run (q26.run i)) (q23 (q26.run i), q27 i) ≤ q16 (q22.run (q26.run i)) (q23 (q26.run i), z) + q19 (q22.run (q26.run i))) (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q22) q26) q58 :) :); (Transfer.tr_ex _ _ (fun d =>
          ∀ (z : Obj.El D.obj), ieval x (ipair q21 d) ≤ ieval x (ipair q21 z) + ε) (fun i d => ∀ (z : q5 (q15.run (q22.run i))), q16 (q22.run i) (q23 i, d) ≤ q16 (q22.run i) (q23 i, z) + q19 (q22.run i)) (Rep.reidx
          (Rep.reidx q6 q15) q22) q60 :) :); have q63 := (Transfer.tr_all _ _ (fun i => ∃ d, ∀ (z : Obj.El D.obj), ieval x (ipair i d) ≤ ieval x (ipair i z) + ε) (fun i i_1 => ∃ d, ∀ (z : q5 (q15.run i)), q16 i (i_1, d) ≤ q16 i
          (i_1, z) + q19 i) (Rep.reidx q3 q15) q62 :); have q117 := (fun (q64 : Reidx q15.stage) (q65 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q15.run (q64.run i))), ∃ d, ∀ (z : q5 (q15.run (q64.run i))), q16 (q64.run i) (i_1, d) ≤ q16
          (q64.run i) (i_1, z) + q19 (q64.run i)) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2 (q15.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q3 q15) q64) :);
          have q67 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ D.obj _ (fun i => q5 (q15.run (q64.run i))) q66 (Rep.reidx (Rep.reidx q6 q15) q64) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :);
          have q112 := (fun (q69 : Obj.El (Arr I.obj D.obj)) (q70 : Reidx q64.stage) (q71 : (i : ShelfModel.Sample) → q2 (q15.run (q64.run (q70.run i))) → q5 (q15.run (q64.run (q70.run i)))) (q72 : Rep q70.stage q69 q71) =>
          have q110 := (fun (q73 : Obj.El I.obj) (q74 : Reidx q70.stage) (q75 : (i : ShelfModel.Sample) → q2 (q15.run (q64.run (q70.run (q74.run i))))) (q76 : Rep q74.stage q73 q75) => have q77 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q15) q64) q70) q74 :); have q82 := (@ieval._proof_1 q10 q12 x (ipair q73 (ieval q69 q73)) :); have q104 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q64) q70) q74 :); have q108 := (fun (q78 : Obj.El D.obj)
          (q79 : Reidx q74.stage) (q80 : (i : ShelfModel.Sample) → q5 (q15.run (q64.run (q70.run (q74.run (q79.run i)))))) (q81 : Rep q79.stage q78 q80) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ I.obj _ (fun i => q2
          (q15.run (q64.run (q70.run (q74.run (q79.run i)))))) (@Transfer.Prog.models_empty q79.stage) (@Rep.reidx _ q4 _ I.obj _ (@Rep.reidx _ q4 _ I.obj _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q64) q70) q74) q79) :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ D.obj _ (fun i => q5 (q15.run (q64.run (q70.run (q74.run (q79.run i)))))) q83 (Rep.reidx q77 q79) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type 3) q4 _ q10 _ (fun i => q2 (q15.run (q64.run (q70.run (q74.run (q79.run i))))) × q5 (q15.run (q64.run (q70.run (q74.run (q79.run i))))))
          (@Transfer.Prog.models_empty q79.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => ℝ) q86 (@Transfer.tr_std q79.stage Type ℝ) :); have q88 := (Rep.reidx
          (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q64) q70) q74) q79 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ x _ (fun i => q16 (q64.run (q70.run (q74.run
          (q79.run i))))) q87 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I.obj D.obj) _ q69 _ (fun i => q71 (q74.run (q79.run i))) q84 (@Rep.reidx _ _ _ q69 _ (@Rep.reidx _ _ _ q69 q71 q72 q74) q79) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I.obj _ q73 _ (fun i => q75 (q79.run i)) q90 (Rep.reidx q76 q79) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I.obj D.obj q69 q73) _ q91 :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I.obj _ q73 _ (fun i => q75 (q79.run i)) q84 (Rep.reidx q76 q79) :); have q94 := (@Transfer.Prog.models_push q79.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × ρ.1.2) (fun ρ => ρ.1.2) D.obj (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2) I.obj (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ =>
          Type 3) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) q4 Transfer.Prog.empty I.obj) D.obj) q73) (ieval q69 q73) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q64.run (q70.run (q74.run (q79.run i)))))⟩, q5 (q15.run (q64.run (q70.run
          (q74.run (q79.run i)))))⟩, q75 (q79.run i)⟩) (fun i => q71 (q74.run (q79.run i)) (q75 (q79.run i))) q93 q92 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I.obj D.obj q73 (ieval q69 q73)) _ q94 :);
          have q96 := (@Transfer.Prog.models_push q79.stage ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q10 q44 (ipair q73 (ieval q69 q73)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q64.run (q70.run (q74.run
          (q79.run i))))) × q5 (q15.run (q64.run (q70.run (q74.run (q79.run i)))))⟩, ℝ⟩, q16 (q64.run (q70.run (q74.run (q79.run i))))⟩) (fun i => (q75 (q79.run i), q71 (q74.run (q79.run i)) (q75 (q79.run i)))) q89 q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ieval x (ipair q73 (ieval q69 q73))) _ (fun i => q16 (q64.run (q70.run (q74.run (q79.run i)))) (q75 (q79.run i), q71 (q74.run (q79.run i)) (q75 (q79.run i))))
          (@Transfer.Prog.models_empty q79.stage) (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q96) :); have q98 := (@instAddHy._proof_1 ℝ Real.instAdd (ieval x (ipair q73 q78)) ε :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) D.obj _ q78 _ q80 q93 q81 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I.obj D.obj q73 q78) _ q99 :); have q101 := (@Transfer.Prog.models_push q79.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q10 q44 (ipair q73 q78) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q64.run (q70.run (q74.run (q79.run i))))) × q5 (q15.run (q64.run (q70.run (q74.run
          (q79.run i)))))⟩, ℝ⟩, q16 (q64.run (q70.run (q74.run (q79.run i))))⟩) (fun i => (q75 (q79.run i), q80 i)) q89 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 q12 x (ipair q73 q78)) _ q101 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ieval x (ipair q73 q78)) _ (fun i => q16 (q64.run (q70.run (q74.run (q79.run i)))) (q75 (q79.run i), q80 i)) (@Transfer.Prog.models_empty q79.stage) q102 :);
          have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ ε _ (fun i => q19 (q64.run (q70.run (q74.run (q79.run i))))) q103 (Rep.reidx q104 q79) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ieval x
          (ipair q73 q78) + ε) _ (fun i => q16 (q64.run (q70.run (q74.run (q79.run i)))) (q75 (q79.run i), q80 i) + q19 (q64.run (q70.run (q74.run (q79.run i))))) q97 (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q105) :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q106 :) :); (@Transfer.tr_all q74.stage D.obj (fun i => q5 (q15.run (q64.run (q70.run (q74.run i))))) (fun z => ieval x (ipair q73 (ieval q69 q73)) ≤ ieval x
          (ipair q73 z) + ε) (fun i z => q16 (q64.run (q70.run (q74.run i))) (q75 i, q71 (q74.run i) (q75 i)) ≤ q16 (q64.run (q70.run (q74.run i))) (q75 i, z) + q19 (q64.run (q70.run (q74.run i)))) q77 q108 :) :); (Transfer.tr_all _ _
          (fun i => ∀ (z : Obj.El D.obj), ieval x (ipair i (ieval q69 i)) ≤ ieval x (ipair i z) + ε) (fun i i_1 => ∀ (z : q5 (q15.run (q64.run (q70.run i)))), q16 (q64.run (q70.run i)) (i_1, q71 i i_1) ≤ q16 (q64.run (q70.run i))
          (i_1, z) + q19 (q64.run (q70.run i))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q64) q70) q110 :) :); have q113 := (@Transfer.tr_ex q64.stage (Arr I.obj D.obj) (fun i => q2 (q15.run (q64.run i)) → q5 (q15.run (q64.run i)))
          (fun t => ∀ (i : Obj.El I.obj) (z : Obj.El D.obj), ieval x (ipair i (ieval t i)) ≤ ieval x (ipair i z) + ε) (fun i t => ∀ (i_1 : q2 (q15.run (q64.run i))) (z : q5 (q15.run (q64.run i))), q16 (q64.run i) (i_1, t i_1) ≤ q16
          (q64.run i) (i_1, z) + q19 (q64.run i)) q68 q112 :); have q115 := (fun (q114 : ShelfModel.Sample) => q0 _ _ _ _ (q65 q114) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q113 q115) :) :);
          (Transfer.dischargeProof _ _ _ sel _ q63 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q118 :) :); (Transfer.discharge _ _ q18 _ _ q14 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 (Type 4) (Type 3)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q123 :)
        exact Transfer.doneClose _ _ q125); clear x hx h ε e p b sel; intro capture capture x ε sel)
    exact Classical.axiomOfChoice sel
  exact ⟨t,fun i d => Scale.R.le_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := Scale.R.val (f i (ieval t i)) - Scale.R.val (f i d)
                                              let q3 := max q2 0
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Tropic.Step.zero q5
                                              let q7 := Tropic.Op.sub q5 q3 q6
                                              let q8 := Tropic.Step.one q5
                                              let q9 := ieval x (ipair i (ieval t i))
                                              let q10 := q9 - Scale.R.val (f i (ieval t i))
                                              let q11 := ieval x (ipair i d)
                                              let q12 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q3)) (Tropic.fork q5 4
                                                                                 (Tropic.fork q5 3 (fun h => ε) fun h => q8) (Tropic.fork q5 5 (fun h => q10) fun h => q2))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h =>
                                                Scale.R.val (f i d)) fun h => Scale.R.val (f i (ieval t i))) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q3 q2) fun h => q11)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q11 + ε)
                                                fun h => Tropic.Op.sub q5 q9 (q11 + ε)) (Tropic.fork q5 13 (fun h => q9) fun h => q11 - Scale.R.val (f i d)))) }
                                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q3 29 rfl rfl)
                                                (Tropic.Op.subRow q5 q3 q6)
                                              have q14 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                              have q15 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q5 q12 1 q6 29 rfl rfl) rfl
                                              let q17 := Tropic.Step.two q5
                                              have q18 := Tropic.spot_intro q5 q12 14 (q11 - Scale.R.val (f i d)) 29 rfl rfl
                                              have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 (q11 - Scale.R.val (f i d))) (@Iff.refl _) (h i d)
                                              have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q2 _ (@Tropic.spot_intro q5 q12 6 q2 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 7 _ 29 rfl rfl) _ _
                                                (@Tropic.spot_intro q5 q12 8 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 9 _ 29 rfl rfl) q2 _
                                                (@Tropic.spot_intro q5 q12 6 q2 29 rfl rfl) q3 _ (Tropic.spot_intro q5 q12 2 q3 29 rfl rfl) (@Tropic.Op.subRow q5 q3 q2)) _ (Tropic.Lin.rzNeg _ _ _ q13))
                                              have q22 := Tropic.spot_intro q5 q12 7 (Scale.R.val (f i d)) 29 rfl rfl
                                              have q23 := Tropic.Lin.radd _ _ _ _ q18 _ _ q22 _ _ (Tropic.spot_intro q5 q12 10 q11 29 rfl rfl) (Tropic.Op.subRow q5 q11 (Scale.R.val (f i d)))
                                              have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q10 _ (@Tropic.spot_intro q5 q12 5 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 8 _ 29 rfl rfl) q9 _
                                                (@Tropic.spot_intro q5 q12 13 q9 29 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _ q23
                                              have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 q11 _ (@Tropic.spot_intro q5 q12 10 q11 29 rfl rfl) ε _ (@Tropic.spot_intro q5 q12 3 ε 29 rfl rfl) _ _
                                                (@Tropic.spot_intro q5 q12 11 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 11 _ 29 rfl rfl) q9 _
                                                (@Tropic.spot_intro q5 q12 13 q9 29 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _ q24
                                              have q26 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q25)
                                              have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) q6)
                                              have q28 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q12 1 q6 29 rfl rfl) q27
                                              have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) e
                                              have q42 := fun (q40 : Tropic.Good q5 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good q5 true true ε) (Tropic.Op.ltNot q5 q6 ε) p (Tropic.Step.of_zero q5 ε true q40)
                                              have q48 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 (q11 + ε))) (Tropic.Op.leSub q5 q9 (q11 + ε)) (ht i d)
                                              have q49 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q12 12 _ 29 rfl rfl) q48
                                              have q52 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q10) (@Iff.refl _) (h i (ieval t i))
                                              have q73 := fun (q1 : ¬AlmostLE (Scale.v G) (Scale.R.val (f i (ieval t i))) (Scale.R.val (f i d))) => have q31 := (fun (q30 : ¬Tropic.Cmp q5 (Scale.v G) q8 q3) => q1 (@Iff.mpr _ _
                                                (@Iff.refl _) q30) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q5 q12 4 q8 29 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q3 29 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q5
                                                (Scale.v G)) :); have q69 := (fun (q16 : Tropic.Cmp q5 q17 q3 q7) => have q35 := (fun (q29 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q3 q2)) => Tropic.Step.cmp_link _ _ _ _ q16 q33
                                                (Tropic.Op.maxComp q5 q2 q6 q29) :); have q36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _
                                                (@Tropic.spot_intro q5 q12 9 _ 29 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q37 :);
                                                have q46 := (fun (q39 : Tropic.Cmp q5 q17 q7 ε) => have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q17 q3 _
                                                (Tropic.spot_intro q5 q12 2 q3 29 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) q16 q33 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q17 q7 _
                                                (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) ε _ (Tropic.spot_intro q5 q12 3 ε 29 rfl rfl) q39 (@Tropic.Step.cmp_link q5 q17 q3 q7 q16 q33) (@Tropic.Mag.twoMark q5 _))) :);
                                                have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 ε 29 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q8 29 rfl rfl) q32 q42 _ q44 (@Tropic.checked q5 q12 _ 29 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 ε 29 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 29 3))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q49 :); have q56 := (fun (q51 : Tropic.Promo q5 false q7 q10) =>
                                                have q53 := (Tropic.Step.cmp_link _ q17 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_link _ _ _ _ q16 q33) :); have q54 := (Tropic.Mag.plus _ _ _ _ q43 _
                                                (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q17 q3 _ (Tropic.spot_intro q5 q12 2 q3 29 rfl rfl) q7 _ (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) q16 q33
                                                (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q17 q7 _ (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 5 q10 29 rfl rfl)
                                                (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_link _ _ _ _ q16 q33) (@Tropic.Mag.twoMark q5 _))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q5 q12 5 q10 29 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q8 29 rfl rfl) q52 q53 _ q54 (@Tropic.checked q5 q12 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
                                                have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q10 29 rfl rfl) q56 :); have q62 := (fun (q60 : Tropic.Good q5 true true q7) =>
                                                have q61 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q5 q2 q6) q60 :); (Tropic.Step.cmp_link _ _ _ _ q16 q33 q61 :) :); have q64 := (fun (q20 : ¬Tropic.Promo q5 true q7 (q11 - Scale.R.val
                                                (f i d))) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q20) :);
                                                have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q38) _ (Tropic.Lin.plus _ _ _ _ _ q50 _ q58) :); (Tropic.Lin.finish q5 q12 true q7 true (Tropic.Pack.spot
                                                (Nat.pow 29 0)) (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))) q59 0 (@Tropic.checked q5 q12 _ 29 rfl rfl) q62 :) :);
                                                have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q66 := (Tropic.Step.cmp_link _ q17 _ _ q65 (Tropic.Step.cmp_link _ _ _ _ q16 q33) :);
                                                have q67 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q17 q3 _ (Tropic.spot_intro q5 q12 2 q3 29 rfl rfl) q7 _
                                                (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) q16 q33 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q12 _ q17 q7 _ (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) _ _ q18 q65
                                                (Tropic.Step.cmp_link _ _ _ _ q16 q33) (@Tropic.Mag.twoMark q5 _))) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q5 q12 4 q8 29 rfl rfl) q19 q66 _ q67
                                                (@Tropic.checked q5 q12 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 0 q7 29 rfl rfl) q69 :);
                                                have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q15 (Tropic.Pack.spot (Nat.pow 29 0)) q70 :);
                                                (Tropic.Lin.finish q5 q12 false q3 false (Tropic.Pack.spot (Nat.pow 29 2)) (@Tropic.spot_intro _ _ 2 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
                                                   (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q71) 0 (@Tropic.checked q5 q12 _ 29 rfl rfl) q33 :)
                                              exact Classical.byContradiction q73))⟩

variable [Testable I]

theorem min (ha : Covered α)
    (f : ∀ i, α i → G.R) (hf : Legal f) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i y, f i (x i) ≤ f i y := by
  obtain ⟨D,ne,e,_,surj⟩ := ha
  obtain ⟨P,r,s,eq⟩ := Testable.exists_retract (A := I)
  obtain ⟨t,ht⟩ := internal_min ne (fun i d => f (r i) (e (r i) d)) (by exact fun I_1 => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (hf J_1) (Plot.app (legal_ieval_const r J_1) (Plot.app
                                                                          (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (Plot.app (‹Legal e› J_1) (Plot.app (legal_ieval_const r J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) ‹Plot x_1›))
  refine ⟨fun i => e i (t (s i)),by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (‹Legal e› J) ‹Plot x›) (Plot.app (legal_ieval_const t J) (Plot.app (legal_ieval_const s J) ‹Plot x›)),fun i y => ?_⟩
  obtain ⟨d,rfl⟩ := surj i y
  have h : f (r (s i)) (e _ (t (s i))) ≤ f (r (s i)) (e _ d) := ht _ d
  rwa [eq] at h

theorem max (ha : Covered α)
    (f : ∀ i, α i → G.R) (hf : Legal f) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i y, f i y ≤ f i (x i) :=
  let ⟨x,lx,h⟩ := ha.min (fun i y => -f i y) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_neg J_1) (Plot.app (Plot.app (hf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
  ⟨x,lx,fun i y => neg_le_neg_iff.mp (h i y)⟩

theorem zeros (ha : Covered α) (f : ∀ i, α i → G.R) (hf : Legal f)
    (ex : ∀ i, ∃ y, f i y = 0) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i, f i (x i) = 0 := by
  obtain ⟨x,lx,h⟩ := ha.min (fun i y => |f i y|) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_abs J_1) (Plot.app (Plot.app (hf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
  refine ⟨x,lx,fun i => ?_⟩
  obtain ⟨y,hy⟩ := ex i
  simpa [hy] using h i y

end Covered

/-- Legal scalar defect detecting equality, no metric axioms needed. -/
def Detectable (G : Scale) (α : I → Type u) {S : Space} [∀ i, Law (α i) S] : Prop :=
  ∃ d : ∀ i, α i → α i → G.R, Legal d ∧ ∀ i x y, d i x y = 0 ↔ x = y

namespace Covered
variable {G : Scale}

theorem lift [Testable I] {α : I → Type u} {β : I → Type v} {S T : Space}
    [∀ i, Law (α i) S] [∀ i, Law (β i) T]
    (ha : Covered α) (db : Detectable G β)
    (f : ∀ i, α i → β i) (lf : Legal f) (z : ∀ i, β i) (lz : Legal z)
    (ex : ∀ i, ∃ y, f i y = z i) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i, f i (x i) = z i := by
  obtain ⟨d,_,det⟩ := db
  simpa only [det] using ha.zeros (fun i y => d i (f i y) (z i)) (by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (‹Legal d› J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                       (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (lf J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                                       (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (lz J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
    (by simpa only [det] using ex)


end Covered
end OAI.NumberTheory.RankCircuits.NSA
