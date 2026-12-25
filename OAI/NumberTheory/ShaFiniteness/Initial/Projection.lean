-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Fits
public import OAI.NumberTheory.ShaFiniteness.Initial.BundleStripe
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Mask
public import OAI.NumberTheory.ShaFiniteness.Initial.Plans
public import OAI.NumberTheory.ShaFiniteness.Initial.Warm

/-!
# Real width pole of the row
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace Play

variable (u : Play)

private theorem proj_ok (σ : u.d.Br) :
    u.z.OkB (u.sendB (u.d.proj {σ})) :=
  u.sendB_ok (fun τ => ((u.d.good_proj _) τ).integral)

private theorem proj_ht (σ : u.d.Br) :
    u.z.htB (u.sendB (u.d.proj {σ})) ≤ 0 := by
  -- standard supremum-attainment step, as in Setup.sendB_ht
  obtain ⟨τ,e⟩ : ∃ τ, u.params.htB (u.sendB (u.d.proj {σ})) =
      u.params.ht (u.sendB (u.d.proj {σ}) τ) := by
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K) (capture_3 : ℕ), ∃ τ, (⨆ i, rowHt (capture_2 i)) / Nat.cast capture_3 = rowHt
       (capture_2 τ) / Nat.cast capture_3 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q7 := u.d
        let q8 := Setup.params u.toSetup
        let q9 := q8.k
        let q10 := NF.Gal q9
        have q11 := NF.Gal._proof_1 (⟨PUnit.unit, field q7⟩)
        let q13 := q8.L
        let q21 := Params.mat q8
        let q27 := Params.branch q8
        let q28 := Setup.sendB u.toSetup (Script.proj q7 {σ})
        have q35 := Params.htB._proof_1 q8 q28
        let q36 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
          (fixed StationField) Transfer.Prog.empty q9) q13) q28) (fixed ℝ) q35
        let q37 := q8.n
        let q38 : (Hy ℝ) := hnatCast q37
        have q39 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q36 q38
        have q71 := @NumberField.to_charZero _ _ (Script.numberField q7)
        have q85 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => Gal((field q7).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q83 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q81 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7.S q5) => have q15 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q7.S _ q5 q14 q6 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 i × q5 i)
          (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 i × q5 i) q17 q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ q9 _ (fun i => field q7) q18 (@Transfer.tr_std q1 StationField (field q7)) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field q7).K) q12 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :);
          have q80 := (fun (q24 : Reidx q1) (q25 : (i : ShelfModel.Sample) → Gal((field q7).K/ℚ) → Matrix (q2 (q24.run i) × q5 (q24.run i)) (q2 (q24.run i) × q5 (q24.run i)) (field q7).K) (q26 : Rep q24.stage q28 q25) => have q78 := (fun
          (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q24.stage q7.n q29) => have q72 : (∀ (q31 : NSA.Obj.El q10) (q32 : Reidx q24.stage) (q33 : ShelfModel.Sample → Gal((field q7).K/ℚ)), Rep q32.stage (α := fun (i : ShelfModel.Sample) =>
                                                                            Gal((field q7).K/ℚ)) q31 q33 → Transfer.Tr q32.stage (Params.htB q8 q28 = Params.ht q8 (ieval q28 q31)) fun (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk
                                                                            (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (⨆ (i_1 : Gal((field q7).K/ℚ)), rowHt (ι := q2 (q24.run (q32.run i)) × q5 (q24.run
                                                                            (q32.run i))) (q25 (q32.run i) i_1))) (Nat.cast (q29 (q32.run i)))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) ()
                                                                            (⨆ (i_1 : Gal((field q7).K/ℚ)), rowHt (ι := q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i))) (q25 (q32.run i) i_1))) (Nat.cast (q29 (q32.run i)))).2 = HDiv.hDiv
                                                                            (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (rowHt (ι := q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i)))
                                                                            (q25 (q32.run i) (q33 i)))) (Nat.cast (q29 (q32.run i)))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (rowHt (ι := q2
                                                                            (q24.run (q32.run i)) × q5 (q24.run (q32.run i))) (q25 (q32.run i) (q33 i)))) (Nat.cast (q29 (q32.run i)))).2) := (fun (q31 : NSA.Obj.El q10)
          (q32 : Reidx q24.stage) (q33 : ShelfModel.Sample → Gal((field q7).K/ℚ)) (q34 : Rep q32.stage q31 q33) => have q40 := (@Transfer.tr_std q32.stage StationField (field q7) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ q8.k _ (fun i => field q7) (@Transfer.Prog.models_empty q32.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q24.run (q32.run i)))
          (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q24) q32) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.S _ (fun i => q5 (q24.run (q32.run i))) q42 (Rep.reidx (Rep.reidx q6 q24) q32) :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.L _ (fun i => q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i))) q41 q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q27 _ q28 _ (fun i => q25 (q32.run i)) q45 (@Rep.reidx _ q27 _ q28 q25 q26 q32) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q36 _ (fun i => ⨆ i_1, rowHt (q25 (q32.run i) i_1)) (@Transfer.Prog.models_empty q32.stage) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q46) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _
          (fun i => q29 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q30 q32) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q37) _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38 _ (fun i => Nat.cast (q29 (q32.run i))) q47 q49 :); let q51 := (ieval q28 q31 :); let q52 := (NF.ht q51 :);
          have q53 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q52 q38 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i)))
          (@Transfer.Prog.models_empty q32.stage) q44 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i))) q54 q44 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q9 _ (fun i => field q7) q55 q40 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => Gal((field q7).K/ℚ)) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q9 _ _ (@Transfer.Prog.models_empty q32.stage) q40)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i))) (q2 (q24.run
          (q32.run i)) × q5 (q24.run (q32.run i))) (field q7).K) q58 q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q10 q21) _ q28 _ (fun i => q25 (q32.run i)) q59 (@Rep.reidx _ q27 _ q28 q25 q26 q32) :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q10 _ q31 _ q33 q60 q34 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q10 q21 q28 q31) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ q9 _ (fun i => field q7) (@Transfer.Prog.models_empty q32.stage) q40 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 (q24.run (q32.run i)) × q5 (q24.run
          (q32.run i))) q63 q44 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q13 _ (fun i => q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i))) q64 q44 :); have q66 := (@Transfer.Prog.models_push q32.stage
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q9 q13 q13) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q9) q13) q13) q51 (fun i => ⟨⟨⟨PUnit.unit, field q7⟩, q2 (q24.run (q32.run i)) × q5
          (q24.run (q32.run i))⟩, q2 (q24.run (q32.run i)) × q5 (q24.run (q32.run i))⟩) (fun i => q25 (q32.run i) (q33 i)) q65 q62 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q9 q13 q13 q51) _ q66 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q52 _ (fun i => rowHt (q25 (q32.run i) (q33 i))) (@Transfer.Prog.models_empty q32.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q38 _ (fun i => Nat.cast (q29 (q32.run i))) q68 q49 :); (Transfer.tr_eq _ _ (Params.htB q8 q28) (Params.ht q8 q51) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q50) (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q69) :) :);
          have q73 := (@Transfer.tr_ex q24.stage q10 (fun i => Gal((field q7).K/ℚ)) (fun τ => Params.htB q8 q28 = Params.ht q8 (ieval q28 τ)) (fun i τ => (⨆ i_1, rowHt (q25 i i_1)) / Nat.cast (q29 i) = rowHt (q25 i τ) / Nat.cast (q29 i))
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q9 _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q72 :); have q76 := (fun (q74 : ShelfModel.Sample) => q0 (q2 (q24.run q74))
          (q5 (q24.run q74)) (q25 q74) (q29 q74) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q73 q76) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℕ) q78 :) :);
          (Transfer.discharge _ _ q27 _ _ q23 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q83 :)
        exact Transfer.doneClose _ _ q85); intro capture capture capture capture)
    exact exists_eq_ciSup_of_finite.imp fun _ r => congrArg (· / _) r.symm
  obtain ⟨τ,rfl⟩ := u.br_surj τ
  change u.params.htB _ ≤ _
  classical
  rw [e,u.sendB_apply,Script.proj_apply]
  split <;> simp

theorem stripe_pole (p : u.Paid) (s : Stamp) (h : u.z.Dyad (lip s))
    (w : ℝ) {n} (σ : Fin (n+1) → u.d.Br) :
    ((u.z.slot (lip s) (std w) .sep).rack n).pole (u.z.slot (lip s) (std w) .sep)
      (SaleRow.stripe (fun i => u.playX (lip s) (u.d.proj {σ i}))) ≤ₐ[2]
        u.z.G.ofReal (ceiling u.κ s) := by
  unfold playX
  have app : 1 ≼ₐ[u.z.G.v] (lip s).mu := by
    rw [lip_mu]
    have eq : (std s.width : ℝˢ) * std (s.width⁻¹) = 1 := by
      (suffices q0 : Stamp.width s * (Stamp.width s)⁻¹ = 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @instMulHy._proof_1 ℝ Real.instMul (std (Stamp.width s)) (std (Stamp.width s)⁻¹)
          have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q3 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.width s)
          have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Stamp.width s)) _ (fun i => Stamp.width s) q2 q3
          have q5 := @Transfer.tr_std ShelfModel.Stage.first ℝ ((Stamp.width s)⁻¹)
          have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Stamp.width s)⁻¹) _ (fun i => (Stamp.width s)⁻¹) q4 q5
          have q7 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
          exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0))); exact mul_inv_cancel₀ s.width_pos.ne'
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (z u).toSettings
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q7 := Tropic.Step.one q5
     have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => std (Stamp.width s)) fun h => q7) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7) fun h =>
       std (Stamp.width s) * std (Stamp.width s)⁻¹) }) 2 (Tropic.Op.sub q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7) 7 rfl rfl
     have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => std (Stamp.width s)) fun h => q7) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7) fun h =>
       std (Stamp.width s) * std (Stamp.width s)⁻¹) }) 1 q7 7 rfl rfl
     have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => std (Stamp.width s)) fun h => q7) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7)
       fun h => std (Stamp.width s) * std (Stamp.width s)⁻¹) }) 3 (std (Stamp.width s) * std (Stamp.width s)⁻¹) 7 rfl rfl
     have q11 := Tropic.Op.subRow q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7
     have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q11)
     have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q7) eq)
     have q17 := fun (q6 : ¬Tropic.Promo q5 true q7 (std (Stamp.width s) * std (Stamp.width s)⁻¹)) => have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (@Tropic.Lin.ofNotPromo q5 _ q7 _ _ _ q10 q6)
       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 q13) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q12) _ q14 :);
       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q7 7 rfl rfl) _ q15 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
     have q18 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q17)
     have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     let q20 := Scale.v q2.r
     have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q20 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q22 := Tropic.Step.cmp_link q5 q20 q20 q7 (And.left q19) (Tropic.Step.cmp_z _ _ _ _ q21)
     let q23 := Tropic.Step.two q5
     have q25 := fun (q3 : Tropic.Good q5 false false (std (Stamp.width s))) => Tropic.Step.cmp_link _ q23 _ _ q18 q22 (@Tropic.Step.prod_left q5 _ _ _ rfl q3)
     have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => std (Stamp.width s)) fun h => q7) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7)
       fun h => std (Stamp.width s) * std (Stamp.width s)⁻¹) }) 0 (std (Stamp.width s)) 7 rfl rfl
     have q27 := Tropic.Op.orElim _ _ (@And.right _ _ (@trop_std _)) q25
     have q28 := Tropic.Mag.weak _ _ _ q23 _ _ q9 _ _ q26 q27 q22 (Tropic.Mag.twoMark q5 (Scale.v q2.G))
     have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => std (Stamp.width s)) fun h => q7) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 (std (Stamp.width s) * std (Stamp.width s)⁻¹) q7) fun h =>
       std (Stamp.width s) * std (Stamp.width s)⁻¹) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q31 := fun (q1 : ¬Grow (Scale.v q2.G) 1 (std (Stamp.width s))) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q9 q1 q25 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
     exact Classical.byContradiction q31)
  have row := u.z.slot_row (x := std w) (p n) (u.lip_mod s) h app
    u.z.worn_sep u.z.worn_sep _ (fun i => u.proj_ok (σ i)) (fun i => u.proj_ht (σ i))
    (fun i => Station.OkB.route_sep (u.proj_ok (σ i)) _)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (z u).toSettings
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := Curve.Bundle.pole (Curve.Bundle.rack (Station.slot (z u) (lip s) (std w) Swatch.sep) n) (Station.slot (z u) (lip s) (std w) Swatch.sep) (SaleRow.stripe fun i => Plates.br (z u).toPlates (lip s) (Setup.sendB u.toSetup
     (Script.proj u.d {σ i})))
   let q5 := Scale.ofReal q2.G (ceiling u.κ s)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.R.val q4
   let q9 := q8 - Scale.R.val q5
   let q10 := q4 - q5
   let q11 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q10) (@Scale.R.val q2.G 0)
   let q12 := Tropic.Op.sub q7 q11 q9
   let q13 := Tropic.Op.sub q7 q11 (Tropic.Step.zero q7)
   let q14 := Tropic.Step.cost q7 2
   let q15 := Tropic.Step.one q7
   let q16 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => std (ceiling u.κ s)) fun h => q8)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q12)
                                      fun h => q11) (Tropic.fork q7 5 (fun h => q13) fun h => Tropic.Step.zero q7))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => q8 - Station.tax (z u) (lip s)) fun h =>
     ((z u).K0 + 2) * Slot.self (lip s)) (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 (max (q8 - Station.tax (z u) (lip s)) 0) (q8 - Station.tax (z u) (lip s))) fun h => max (q8 - Station.tax (z u) (lip s)) 0)) (Tropic.fork q7 12
     (Tropic.fork q7 11 (fun h => Tropic.Op.sub q7 (((z u).K0 + 2) * Slot.self (lip s)) (std (ceiling u.κ s))) fun h => q14) (Tropic.fork q7 13 (fun h => q15) fun h => 2))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 3 q12 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) (Tropic.Op.subRow q7 q11 q9)
   have q18 := Tropic.spot_intro q7 q16 6 (Tropic.Step.zero q7) 25 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) (Tropic.Op.subRow q7 q11 (Tropic.Step.zero q7))
   have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.spot_intro q7 q16 1 (std (ceiling u.κ s)) 25 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 25 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro q7 q16 2 q8 25 rfl rfl) (Tropic.Op.subRow q7 q8 (std (ceiling u.κ s)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q20
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 11 _ 25 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q7 q16 8 _ 25 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 8 _ 25 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 2 q8 25 rfl rfl) (@Tropic.Op.subRow q7 q8 _)) _ q24
   have q26 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
   have q29 := Tropic.Lin.ofGood _ _ false q11 false _ _ q18 rfl
   have q37 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (ScaleSeq.Q 200000000) (ScaleSeq.Q 300000000) q15) (@Iff.refl _) (ScaleSeq.Q_gap q37)
   have q39 := Tropic.Step.cmp_link q7 q2.bar (ScaleSeq.Q 300000000) q15 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38)
   let q49 := Tropic.Step.two q7
   have q54 := fun (q52 : Tropic.Good q7 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
   have q71 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q9 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.rzNeg q7 q16 _ q17) _ q19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
     (Tropic.Lin.ofGood _ _ false q9 true _ _ q18 rfl)
   have q88 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q16 14 2 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
   have q89 := Tropic.Lin.ofZero q7 q16 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 2))))
     (Tropic.Lin.rzNeg _ _ _ q88)
   have q92 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2)
   have q94 := fun (q87 : ¬Tropic.Cmp q7 q49 2 q15) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) q87 :); have q91 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 13))) q90 2 :); (Tropic.Lin.finish q7 q16 true 2 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q7 q16 14 2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 25 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) 2))
                                    (Tropic.Lin.plus _ _ _ _ _ q89 _ q91) 0 (@Tropic.checked q7 q16 _ 25 rfl rfl) q92 :)
   have q97 := fun (q95 : Tropic.Good q7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 2) (Tropic.Step.of_zero _ _ true q95)
   have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 14 2 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) (Classical.byContradiction q94) q97 (Tropic.Mag.twoMark q7 (Scale.v q2.u))
   have q106 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q7 q16 9 _ 25 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q107 := Tropic.spot_intro q7 q16 11 (Tropic.Op.sub q7 (((z u).K0 + 2) * Slot.self (lip s)) (std (ceiling u.κ s))) 25 rfl rfl
   have q108 := @Iff.mp (Station.tax (z u) (lip s) ≤ std (ceiling u.κ s)) (Tropic.Good q7 true true (Tropic.Op.sub q7 (((z u).K0 + 2) * Slot.self (lip s)) (std (ceiling u.κ s)))) (@Tropic.Op.leSub q7 _ _) (tax_le u s)
   have q109 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q107 q108)
   have q120 := fun (q1 : ¬AlmostLE 2 q4 q5) => have q35 := (fun (q34 : ¬Grow 2 1 (max q10 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q36 := (@Iff.mp _ (Tropic.Cmp q7 2 q15 q11) (@RTrop.grow _ _ _ _)
     (Classical.byContradiction q35) :); have q41 := (fun (q28 : ¬Tropic.Good q7 false false q12) => have q30 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q28 :); have q31 := (Tropic.Lin.ofGood _ _ false q11 false _ _
     (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q29 (Tropic.Pack.spot (Nat.pow 25 5)) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q16 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q32 :); (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
     (Nat.pow 25 5)))) q33 0 (@Tropic.checked q7 q16 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q36 q39) :) :); have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _
     (Tropic.spot_intro q7 q16 3 q12 25 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q18 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q43 :);
     have q48 := (fun (q46 : Tropic.Good q7 false false q13) => Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5))))
     (@Tropic.Lin.plus q7 q16 _ q11 _ (@Tropic.Lin.ofZero q7 q16 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ (@Tropic.Lin.plus q7 q16 _ q11 _ q29 _ (@Tropic.Lin.ofGood q7 q16 _ q11 _ q13 _ (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl) q46))) 0
     (@Tropic.checked q7 q16 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q36 q39) :); have q63 := (fun (q61 : Tropic.Cmp q7 q49 q11 q12) => Tropic.Step.cmp_link _ _ _ _ q61 (Tropic.Step.cmp_link _ _ _ _ q36 q39)
     (Classical.byContradiction q41) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 3 q12 25 rfl rfl) q63 :); have q68 := (fun (q59 : ¬Tropic.Cmp q7 q49 q11 q9) =>
     have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 0 q9 25 rfl rfl) q59 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) q60 (Tropic.Pack.spot (Nat.pow 25 3)) q64 :);
     have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q11 _ (@Tropic.Lin.rzNeg q7 q16 _ q17)) _ q65 :); (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 25 4))
     (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3)))) q66 0 (@Tropic.checked q7 q16 _ 25 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q36 q39) :) :);
     have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q9 25 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q36 q39) (Tropic.Mag.twoMark q7
     (Scale.v q2.u)) :); have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q36 q39) :); have q75 := (fun (q72 : Tropic.Cmp q7 q49 q9 q12) => Tropic.Step.cmp_link _ _ _ _ q72 q73
     (Classical.byContradiction q41) :); have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 3 q12 25 rfl rfl) q75 :); have q80 := (fun (q70 : ¬Tropic.Cmp q7 q49 q9 q13) =>
     have q77 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl) q70 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q76 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 5))) q77 :); (Tropic.Lin.finish q7 q16 false q9 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q7 q16 0 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
     (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q71 _ q78) 0 (@Tropic.checked q7 q16 _ 25 rfl rfl) q73 :) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl)
     (Classical.byContradiction q80) q73 (Tropic.Mag.twoMark q7 (Scale.v q2.u)) :); have q104 := (fun (q45 : Tropic.Promo q7 true q13 (max (q8 - Station.tax (z u) (lip s)) 0)) => have q50 := (Tropic.Step.cmp_link _ q49 _ _
     (@Tropic.Step.promo_cmp q7 q13 _ _ q45) q48 :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.weak q7 q16 _ q49 q13 _ (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 10 _ 25 rfl rfl)
     (@Tropic.Step.promo_cmp q7 q13 _ _ q45) q48 (Tropic.Mag.twoMark q7 (Scale.v q2.u))) :); have q85 := (fun (q51 : Tropic.Cmp q7 q49 q14 q15) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 12 q14 25 rfl rfl) _ _
     (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) q51 q54 (Tropic.Mag.twoMark q7 (Scale.v q2.u)) :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.negUnit q7 q16 _ (@Tropic.Mag.ofOne q7 q16 _
     (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl)))) _ q55 :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q16 12 q14 25 rfl rfl) _ q56 (@Tropic.checked q7 q16 _ 25 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) q36 q39 q57 :); have q83 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q69) _ q82 :);
     have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ row)) q50 _ q83 (@Tropic.checked q7 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Mag.weak _ _ _ q49 _ _
     (Tropic.spot_intro q7 q16 12 q14 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 14 2 25 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q54 (Tropic.Mag.twoMark q7 (Scale.v q2.u)) :); have q99 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.negUnit q7 q16 _ (@Tropic.Mag.ofOne q7 q16 _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q86 _ q98) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q16 12 q14 25 rfl rfl) _ q99 (@Tropic.checked q7 q16 _ 25 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) _ _
     (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) q36 q39 q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q69) _ q82 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q16 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro q7 q16 13 q15 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Curve.Bundle.Budget.pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ row)) q50 _ q102
     (@Tropic.checked q7 q16 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :); have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 10 _ 25 rfl rfl) q104 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10))) q105 _ q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q44) _ q110 :); have q118 := (fun (q112 : Tropic.Good q7 true true q13) =>
     have q113 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7)) q112 :); have q114 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q7 q16 5 q13 25 rfl rfl) q113 :);
     have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q29 (Tropic.Pack.spot (Nat.pow 25 5)) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q11 _ (Tropic.Lin.rzNeg _ _ _ q19)) _ q115 :);
     (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q7 q16 4 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
     (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))) q116 0 (@Tropic.checked q7 q16 _ 25 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ q36 q39) :) :); (Tropic.Lin.finish q7 q16 true q13 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) q111 0 (@Tropic.checked q7 q16 _ 25 rfl rfl) q118 :)
   exact Classical.byContradiction q120)

end Play

namespace Tile
variable {u : Port} {s : Stamp} (t : Tile u s)

theorem fee_row (p : u.Paid) (h : u.z.Dyad (lip s)) (w : ℝ) :
    (WC.Bundle.pi fun _ : u.d.Br => t.sep w).Fee (t.sep w)
      (∑ σ, (t.act (u.d.proj {σ})).comp (Stage.Obj.eval (fun _ => t.obj) σ))
      (ceiling u.κ s) := by
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := u.d.Br)).ne'
  let e := Fintype.equivFinOfCardEq he
  refine Port.fee_blocks (t.sepLink w) (t.sepLink w) _
    (u.stripe_pole p s h w e.symm) (fun σ => t.act (u.d.proj {σ})) (fun σ => ?_)
  obtain ⟨j,rfl⟩ := e.symm.surjective σ
  exact ⟨j,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Init.Tile
