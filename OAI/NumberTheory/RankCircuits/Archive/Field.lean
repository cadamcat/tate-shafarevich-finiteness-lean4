-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.Igneous.Job
public import OAI.NumberTheory.RankCircuits.Square.Station
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square

abbrev Job.nf {E : EC.Env} (j : EC.Job E) : StationField := ⟨j.K⟩

variable (E : EC.Env)

/-- Station field. After standardization, its K is definitionally the job's. -/
def field : NF := Transfer.Prog.read ((_ : PUnit.{1}) × EC.Job E) (fun ρ => StationField) (fun ρ => Job.nf (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => EC.Job E) (fixed (EC.Job E)) Transfer.Prog.empty (job E)) (fixed StationField)
  (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => Job.nf ρ.2) _ (fixed StationField) _ q4 (@Transfer.tr_std q1 (Type 1) StationField) :);
                         (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q6 :)
                       exact Transfer.doneClose _ _ q8))

theorem field_complex : (Transfer.Prog.readProp ((_ : PUnit.{1}) × EC.Job E) (fun ρ => NumberField.IsTotallyComplex (Job.nf (delta% ρ.2)).K) (Transfer.Prog.push PUnit.{1} (fun ρ => EC.Job E) (fixed (EC.Job E)) Transfer.Prog.empty
  (job E))) := by
  (suffices q0 : ∀ (capture : EC.Job E), NumberField.IsTotallyComplex (Job.nf capture).K from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => NumberField.IsTotallyComplex (Job.nf ρ.2).K) _ _ q5 :); have q7 := (Transfer.finish _ _ q6 (fun (q4 : ShelfModel.Sample) => q0 (q2 q4)) :);
        (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q8 :)
      exact Transfer.doneClose _ _ q10); intro capture); exact inferInstanceAs (NumberField.IsTotallyComplex (EC.Job.K _))

theorem field_i : (Transfer.Prog.readProp ((_ : PUnit.{1}) × EC.Job E) (fun (ρ : (_ : PUnit.{1}) × EC.Job E) => ∃ (i : (Job.nf (delta% ρ.2)).K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1)) (Transfer.Prog.push PUnit.{1} (fun
  (ρ : PUnit.{1}) => EC.Job E) (fixed (EC.Job E)) Transfer.Prog.empty (job E))) := by
  (suffices q0 : ∀ (capture : EC.Job E), ∃ (i : (Job.nf capture).K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : PUnit.{1}) × EC.Job E) => ∃ (i : (Job.nf ρ.2).K), i ^ OfNat.ofNat (nat_lit 2) = -OfNat.ofNat (nat_lit 1) :) _ _ q5 :);
        have q7 := (Transfer.finish _ _ q6 (fun (q4 : ShelfModel.Sample) => q0 (q2 q4)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q8 :)
      exact Transfer.doneClose _ _ q10); intro capture); exact EC.Job.exists_i _


private theorem deg_est (j : EC.Job E) :
    Real.log (Module.finrank ℚ j.K) ≤ Real.log E.C + E.C * Real.log j.d := by
  have hc : (0 : ℝ) < E.C := by exact_mod_cast E.C_pos
  have hp : 0 < E.ℓ := E.ell.prop.pos
  have hc' := E.C_pos
  have hd : (0:ℝ) < ((E.ℓ ^ j.k : ℕ) : ℝ) := by positivity
  unfold EC.Job.d
  rw [← Real.log_pow, ← Real.log_mul hc.ne' (pow_pos hd E.C).ne']
  apply Real.log_le_log (by exact_mod_cast Module.finrank_pos)
  have h := Nat.le_of_dvd (by positivity) j.degree
  rw [pow_mul] at h
  exact_mod_cast h

theorem field_deg :
    0 ≤ hlog (field E).dg ∧ hlog (field E).dg ≼ J ^ 8 := by
  have h : 0 ≤ hlog (field E).dg ∧
      hlog (field E).dg ≤ std (Real.log E.C) + std (E.C : ℝ) * hlog (master E) := by
    have g := (field E).dg_ge
    (suffices q0 : ∀ (capture : EC.Job E), (@LE.le ℝ _ 1 (@Nat.cast ℝ _ (@Module.finrank ℚ ((Job.nf capture).K) _ (@Semiring.toAddCommMonoid ((Job.nf capture).K) (@DivisionSemiring.toSemiring ((Job.nf capture).K)
       (@Semifield.toDivisionSemiring ((Job.nf capture).K) (@Field.toSemifield ((Job.nf capture).K) ((Job.nf capture).field))))) (@Algebra.toModule ℚ ((Job.nf capture).K) Rat.commSemiring (@DivisionSemiring.toSemiring ((Job.nf capture).K)
       (@Semifield.toDivisionSemiring ((Job.nf capture).K) (@Field.toSemifield ((Job.nf capture).K) ((Job.nf capture).field)))) (@DivisionRing.toRatAlgebra ((Job.nf capture).K) ((Job.nf capture).field.toDivisionRing) (NF.dg._proof_2
       ⟨PUnit.unit, Job.nf capture⟩)))))) → @And (@LE.le ℝ _ 0 (@Real.log (@Nat.cast ℝ _ (@Module.finrank ℚ ((Job.nf capture).K) _ (@Semiring.toAddCommMonoid ((Job.nf capture).K) (@DivisionSemiring.toSemiring ((Job.nf capture).K)
       (@Semifield.toDivisionSemiring ((Job.nf capture).K) (@Field.toSemifield ((Job.nf capture).K) ((Job.nf capture).field))))) (@Algebra.toModule ℚ ((Job.nf capture).K) Rat.commSemiring (@DivisionSemiring.toSemiring ((Job.nf capture).K)
       (@Semifield.toDivisionSemiring ((Job.nf capture).K) (@Field.toSemifield ((Job.nf capture).K) ((Job.nf capture).field)))) (@DivisionRing.toRatAlgebra ((Job.nf capture).K) ((Job.nf capture).field.toDivisionRing) (NF.dg._proof_2
       ⟨PUnit.unit, Job.nf capture⟩))))))) (@LE.le ℝ _ (@Real.log (@Nat.cast ℝ _ (@Module.finrank ℚ ((Job.nf capture).K) _ (@Semiring.toAddCommMonoid ((Job.nf capture).K) (@DivisionSemiring.toSemiring ((Job.nf capture).K)
       (@Semifield.toDivisionSemiring ((Job.nf capture).K) (@Field.toSemifield ((Job.nf capture).K) ((Job.nf capture).field))))) (@Algebra.toModule ℚ ((Job.nf capture).K) Rat.commSemiring (@DivisionSemiring.toSemiring ((Job.nf capture).K)
       (@Semifield.toDivisionSemiring ((Job.nf capture).K) (@Field.toSemifield ((Job.nf capture).K) ((Job.nf capture).field)))) (@DivisionRing.toRatAlgebra ((Job.nf capture).K) ((Job.nf capture).field.toDivisionRing) (NF.dg._proof_2
       ⟨PUnit.unit, Job.nf capture⟩)))))) (Real.log (Nat.cast E.C) + Nat.cast E.C * Real.log (Nat.cast (EC.Job.d capture)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q6 := field E
        have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → EC.Job E) (q9 : Rep q7 (job E) q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q8
          (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => Job.nf ρ.2) _ (fixed StationField) _ q10 (@Transfer.tr_std q7 (Type 1) StationField) :);
          (Transfer.doneBase q7 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type (EC.Job E)) q12 :)
        let q30 : ℝ := Nat.cast E.C
        let q31 := std (Real.log q30)
        let q32 := std q30
        let q33 := q32 * hlog (master E)
        have q35 := @instMulHy._proof_1 ℝ Real.instMul q32 (hlog (master E))
        have q37 := @hnatCast._proof_1 ℝ Real.instNatCast (masterN E)
        have q54 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q52 := (fun
          (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q6 _ (fun i => Job.nf (q2 i))
          (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q6) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (NF.dg q6) _ (fun i => Nat.cast (Module.finrank ℚ
          (Job.nf (q2 i)).K)) q5 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q51 := (fun (q21 : Reidx q1) (q22 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (Module.finrank ℚ (Job.nf (q2
          (q21.run i))).K))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℝ 0) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ q6 _ (fun i => Job.nf (q2 (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q14) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q1 _ _ _ q2 q3 q21))) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q6) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ (NF.dg q6) _ (fun i => Nat.cast (Module.finrank ℚ (Job.nf (q2 (q21.run i))).K)) (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (NF.dg q6)) _ q26 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog (NF.dg q6)) _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 (q21.run i))).K))) q23 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q31 _ (fun i => Real.log q30) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℝ (Real.log q30)) :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q32 _ (fun i => q30) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℝ q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
          (EC.Job E)) _ (job E) _ (fun i => q2 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q38 :); have q40 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q2 (q21.run i))) (@Transfer.Prog.models_empty q21.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (master E) _ (fun i => Nat.cast (EC.Job.d (q2
          (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q40) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (master E)) _ q41 :); have q43 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ (hlog (master E)) _ (fun i => Real.log (Nat.cast (EC.Job.d (q2 (q21.run i))))) q36 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q33 _ (fun i => q30 * Real.log (Nat.cast (EC.Job.d (q2
          (q21.run i))))) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q43) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q31 q33) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
          (hlog (NF.dg q6)) _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 (q21.run i))).K))) (@Transfer.Prog.models_empty q21.stage) q27 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q31 + q33) _ (fun i =>
          Real.log q30 + q30 * Real.log (Nat.cast (EC.Job.d (q2 (q21.run i))))) q46 q45 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :); have q50 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q29 q48) (fun
          (q49 : ShelfModel.Sample) => q0 _ (q22 q49)) :); (Transfer.doneBase q21.stage _ q50 :) :); (Transfer.dischargeProof _ _ _ g _ q20 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q52 :)
        exact Transfer.doneClose _ _ q54); clear g; intro capture g)
    exact ⟨Real.log_nonneg g, deg_est E _⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (NF.dg (field E))
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := J ^ 8
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q11 := Q 200
   have q14 := fun (q10 : Tropic.Good q7 false false q4) => have q12 := (Tropic.Step.of_zero q7 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q11 q4 7 rfl) q10) :);
     (@Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q11) (@And.left _ _ (@Q_large _)) q12 :)
   let q15 := Tropic.Step.one q7
   let q16 := hlog (master E)
   let q17 : (Tropic.Basis q7) := { base := 39, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q2) fun h => q15)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => std (Nat.cast E.C))
                                      fun h => q16) (Tropic.fork q7 5 (fun h => std (Nat.cast E.C) * q16) fun h => primeLog E))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q4 * primeLog E) (Tropic.fork q7 8 (fun h => std (Real.log
     (Nat.cast E.C))) fun h => std (Real.log (Nat.cast E.C)) + std (Nat.cast E.C) * q16)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Op.sub q7 q2 (std (Real.log (Nat.cast E.C)) + std (Nat.cast E.C) * q16)) fun h => q11)
     (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q15 (primeLog E)) fun h => Tropic.Op.sub q7 q16 (q4 * primeLog E)))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl)
   have q19 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q20 := Tropic.spot_intro q7 q17 3 (std (Nat.cast E.C)) 39 rfl rfl
   have q22 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 8 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 39 rfl rfl) _ _
     (@Tropic.spot_intro q7 q17 9 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 10 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 9 _ 39 rfl rfl) q2 _ (Tropic.spot_intro q7 q17 1 q2 39 rfl rfl)
     (@Tropic.Op.subRow q7 q2 _)))
   have q23 := Tropic.spot_intro q7 q17 8 (std (Real.log (Nat.cast E.C))) 39 rfl rfl
   have q25 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q18) 7
   have q28 := fun (q26 : Tropic.Good q7 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q11 true q26)
   have q29 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q17 11 q11 39 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q4 39 rfl rfl) _ rfl q28
   have q30 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q29)
   have q33 := fun (q31 : Tropic.Good q7 false false q15) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q31)
   have q34 := Tropic.Mag.strong _ _ q8 _ _ _ (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl) _ _ (Tropic.spot_intro q7 q17 11 q11 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q33
   have q44 := Tropic.spot_intro q7 q17 10 (Tropic.Op.sub q7 q2 (std (Real.log (Nat.cast E.C)) + std (Nat.cast E.C) * q16)) 39 rfl rfl
   have q45 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 (std (Real.log (Nat.cast E.C)) + std (Nat.cast E.C) * q16))) (@Tropic.Op.leSub q7 q2 _) (@And.right _ _ h)
   have q61 := Tropic.spot_intro q7 q17 6 (primeLog E) 39 rfl rfl
   have q63 := Tropic.spot_intro q7 q17 12 (Tropic.Op.sub q7 q15 (primeLog E)) 39 rfl rfl
   have q64 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q7 true true (Tropic.Op.sub q7 q15 (primeLog E))) (Tropic.Op.leSub q7 q15 (primeLog E)) (And.left (primeLog_size E))
   have q68 := fun (q62 : ¬Tropic.Promo q7 true q15 (primeLog E)) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q61 q62) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 12))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q63 q64) :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q17 _ q15 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 12 _ 39 rfl rfl) _ _ q61 q15 _
     (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl) (@Tropic.Op.subRow q7 q15 _))) _ q65 :); (Tropic.Lin.finish q7 q17 true q15 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 39 12))))) q66 0 (@Tropic.checked q7 q17 _ 39 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
   have q70 := Tropic.Step.prod_nz q7 q4 (primeLog E) (q4 * primeLog E) rfl q14 (Tropic.Step.cmp_link _ q8 _ _ q69 q33)
   have q71 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q17 0 q4 39 rfl rfl) _ _ q61 _ _ (@Tropic.spot_intro q7 q17 7 _ 39 rfl rfl) rfl q70
   have q72 := Tropic.Mag.weak _ _ _ q8 _ _ q61 _ _ (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q8 _ _ q69 q33) (Tropic.Mag.rootMark q7 q8)
   have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q71) _ q72
   have q75 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 7 _ 39 rfl rfl) q16 _
     (Tropic.spot_intro q7 q17 4 q16 39 rfl rfl) (@Tropic.Op.subRow q7 q16 _)))
   have q77 := Tropic.spot_intro q7 q17 13 (Tropic.Op.sub q7 q16 (q4 * primeLog E)) 39 rfl rfl
   have q78 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q16 (q4 * primeLog E))) (@Tropic.Op.eqSub q7 q16 _) (log_master E)
   have q88 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 2))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))))) 39 rfl rfl
   have q90 := fun (q1 : ¬(0 ≤ q2 ∧ Grow 2 q2 q4)) => have q9 := (fun (q5 : Tropic.Cmp q7 q8 q2 q4) => q1 (@And.intro _ _ (@And.left _ _ h) q5) :); have q41 := (fun (q24 : Tropic.Promo q7 true q2 (std (Real.log (Nat.cast E.C)))) =>
     have q35 := (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q36 := (Tropic.Mag.weak _ _ _ q8 _ _ q23 _ _ (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl) (@And.left _ _
     (@trop_std _)) q35 (Tropic.Mag.rootMark q7 q8) :); have q37 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q17 1 q2 39 rfl rfl) _ _ q23 (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_z _ _ _ _ q9)
     (Tropic.Mag.rootMark q7 q8) :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 8) _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) :); have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q30) _ q38 :);
     have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q4 39 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q2 39 rfl rfl) q9 q14 _ q39 (@Tropic.checked q7 q17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :);
     have q42 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q41) :); have q49 := (fun (q47 : Tropic.Good q7 true true q2) =>
     have q48 := (Tropic.Step.sign_zero q7 q2 (@And.left _ _ h) q47 :); (Tropic.Step.cmp_z _ _ _ _ q9 q48 :) :); have q51 := (fun (q21 : ¬Tropic.Promo q7 true q2 (std (Nat.cast E.C) * q16)) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q17 5 _ 39 rfl rfl) q21 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q44 q45) :); (Tropic.Lin.finish q7 q17 true q2 true (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q7 q17 1 q2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot
     (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 10))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0 (@Tropic.checked q7 q17 _ 39 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q53 := (Tropic.Step.cmp_link _ q8 _ _ q52
     (Tropic.Step.cmp_z _ _ _ _ q9) :); have q54 := (Tropic.Mag.ofMul _ _ _ _ q20 _ _ (Tropic.spot_intro q7 q17 4 q16 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 39 rfl rfl) rfl q53 :); have q57 := (fun (q55 : Tropic.Good q7 false false
     (std (Nat.cast E.C))) => Tropic.Step.cmp_link _ q8 _ _ q52 (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Step.prod_left q7 _ q16 _ rfl q55) :); have q58 := (Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ (Tropic.spot_intro q7 q17 2 q15 39 rfl rfl)
     (@And.left _ _ (@trop_std _)) q57 (Tropic.Mag.rootMark q7 q8) :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q8 _ q54) _ q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q19 2) _ q59 :);
     have q82 := (fun (q80 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ q8 _ _ q52 (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Step.prod_right q7 _ q16 _ rfl q80) :); have q84 := (fun (q74 : ¬Tropic.Cmp q7 q8 q16
     (q4 * primeLog E)) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q17 7 _ 39 rfl rfl) q74 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) q76 (Tropic.Pack.spot
     (Nat.pow 39 13)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q77 q78) :); (Tropic.Lin.finish q7 q17 false q16 false (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.spot_intro q7 q17 4 q16 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot
     (Nat.pow 39 13)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q79) 0 (@Tropic.checked q7 q17 _ 39 rfl rfl) q82 :) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 4 q16 39 rfl rfl) _ _
     (@Tropic.spot_intro q7 q17 7 _ 39 rfl rfl) (Classical.byContradiction q84) q82 (Tropic.Mag.rootMark q7 q8) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 q8 q8 q2 _ (Tropic.spot_intro q7 q17 1 q2 39 rfl rfl) _ _
     (@Tropic.spot_intro q7 q17 5 _ 39 rfl rfl) q52 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q7 q8)) _ q85 :); have q87 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q73 _ q86) :);
     have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q4 39 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q2 39 rfl rfl) q9 q14 _ q87 q88 :); (Tropic.Mag.finish _ _ q89 :)
   exact Classical.byContradiction q90)


theorem job_unram [PlaceAPI] (j : EC.Job E) (p : Nat.Primes) (hp : p ∉ E.bad) :
    Unram j.K p :=
  (PlaceAPI.unram_iff (IsAlgClosed.lift (R := ℚ)).toRingHom).mpr (j.unr hp _)

/-- Calibrated staff of the station field. -/
structure Staff where
  kit : (field E).kits
  kit_mod : (QS 200).Mod ((field E).kitCost kit)
  rd_mod : (QS 200).Mod (field E).rd
  ram (p : HPrime) : (field E).Ram p → (Transfer.Prog.readProp ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => (delta% ρ.2) ∈ E.bad) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p))

theorem field_rd [PlaceAPI] : (QS 200).Mod (field E).rd := by
  have h : (field E).rd ≤
      hlog (field E).dg + std (∑ p ∈ E.bad, Real.log p.val) := by
    (suffices q0 : ∀ (capture : EC.Job E), rdLog (Job.nf capture).K ≤ Real.log (Nat.cast (Module.finrank ℚ (Job.nf capture).K)) + ∑ p ∈ E.bad, Real.log (Nat.cast p.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q4 (job E) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q5
          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => Job.nf ρ.2) _ (fixed StationField) _ q7 (@Transfer.tr_std q4 (Type 1) StationField) :); (Transfer.doneBase q4 _ q8 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type (EC.Job E)) q9 :)
        let q17 := NF.dg (field E)
        let q18 := std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))
        have q19 := @instAddHy._proof_1 ℝ Real.instAdd (hlog q17) q18
        have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (field E) _
          (fun i => Job.nf (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.rd._proof_1 (field E)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.rd
          (field E)) _ (fun i => rdLog (Job.nf (q2 i)).K) (@Transfer.Prog.models_empty q1) q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 (field E)) _ q14 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q17 _ (fun i => Nat.cast (Module.finrank ℚ (Job.nf (q2 i)).K)) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q17) _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q17) _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 i)).K))) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => ∑ p ∈ E.bad, Real.log (Nat.cast p.val)) q23 (@Transfer.tr_std q1 ℝ _) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q17 + q18) _ (fun i => Real.log (Nat.cast
          (Module.finrank ℚ (Job.nf (q2 i)).K)) + ∑ p ∈ E.bad, Real.log (Nat.cast p.val)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q24) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :);
          have q28 := (Transfer.finish _ _ q26 (fun (q27 : ShelfModel.Sample) => q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q29 :)
        exact Transfer.doneClose _ _ q31); intro capture)
    exact PlaceAPI.rdLog_le _ _ (job_unram E _)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := NF.rd (field E)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 200
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Scale.v (QS 200)
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@QS_cmp _)) q8
   have q13 := Tropic.spot_intro q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                          (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) 3 (hlog (NF.dg (field E))) 39 rfl rfl
   have q14 := Tropic.spot_intro q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                          (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) 2 (std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) 39 rfl rfl
   have q15 := Tropic.spot_intro q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                          (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) 4 (hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) 39 rfl rfl
   have q16 := @Eq.refl (Obj.El (fixed ℝ)) (hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))
   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 39 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 _ 1 q2 39 rfl rfl) (@Tropic.Op.subRow q5 q2 _)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q17
   let q20 := Tropic.Step.two q5
   have q21 := Tropic.spot_intro q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                          (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) 0 q10 39 rfl rfl
   have q22 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q21)
   have q23 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q22) 7
   have q24 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q5 _ q9 q9 q6 _ (@Tropic.spot_intro q5 _ 6 q6 39 rfl rfl) q10 _ q21 (@And.right _ _ (@QS_cmp _)) q8 (@Tropic.Mag.rootMark q5 q9)) 8
   have q31 := Tropic.spot_intro q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                          (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) 5 (Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) 39 rfl rfl
   have q32 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))))) (@Tropic.Op.leSub q5 q2 _) h
   have q41 := trop_std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))
   have q44 := Tropic.spot_intro q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                          (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) 1 q2 39 rfl rfl
   have q45 := Tropic.checked q5 (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg
                                       (field E)))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std
     (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6) fun h => J ^ 8)) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 1)))))) 39 rfl rfl
   have q47 := fun (q1 : ¬Scale.Mod (QS 200) q2) => have q29 := (fun (q19 : Tropic.Cmp q5 q20 q2 (hlog (NF.dg (field E)))) => have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q9 q20 _ _ q13 _ _
     (@Tropic.spot_intro q5 _ 7 _ 39 rfl rfl) (@And.right _ _ (@field_deg E)) (@Tropic.Step.cmp_link q5 q20 q2 _ q19 (@Tropic.Step.cmp_z q5 q9 q2 q10 q1)) (@Tropic.Mag.twoMark q5 q9)) _ (@Tropic.Mag.weak q5 _ q9 q20 q2 _
     (@Tropic.spot_intro q5 _ 1 q2 39 rfl rfl) _ _ q13 q19 (@Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Tropic.Mag.twoMark q5 q9)) :); have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q9 _ (@Tropic.Mag.ofPow q5 _ q6 _
     (@Tropic.spot_intro q5 _ 6 q6 39 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 39 rfl rfl) 8 rfl q8)) _ q25 :); have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) _ q26 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 0 q10 39 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q2 39 rfl rfl) q1 q11 _ q27 (@Tropic.checked q5 _ _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.plus q5
     (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg (field E)))) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6)
     fun h => J ^ 8)) } : (Tropic.Basis q5)) :) true q2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Lin.ofZero _ _ true q2 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q29) :); have q36 := (fun (q34 : Tropic.Good q5 true true q2) => have q35 := (Tropic.Step.sign_zero q5 q2 (NF.rd_nonneg (field E)) q34 :);
     (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q35 :) :); have q38 := (fun (q12 : ¬Tropic.Promo q5 true q2 (std (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :); (Tropic.Lin.finish q5
     (({ base := 39, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => hlog (NF.dg (field E)))) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val))) fun h => Tropic.Op.sub q5 q2 (hlog (NF.dg (field E)) + std (∑ p ∈ E.bad, Real.log (Nat.cast p.val)))) (Tropic.fork q5 6 (fun h => q6)
     fun h => J ^ 8)) } : (Tropic.Basis q5)) :) true q2 true (Tropic.Pack.spot (Nat.pow 39 1)) (@Tropic.spot_intro q5 _ 1 q2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q5 _ _ 39 rfl rfl) q36 :) :); have q39 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38) :); have q40 := (Tropic.Step.cmp_link _ q20 _ _ q39
     (Tropic.Step.cmp_z q5 q9 q2 q10 q1) :); have q42 := (Tropic.Mag.weak _ _ _ q20 _ _ q14 _ _ q21 (And.left q41) q40 (Tropic.Mag.twoMark q5 q9) :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.weak q5 _ q9 q20 q2 _
     (@Tropic.spot_intro q5 _ 1 q2 39 rfl rfl) _ _ q14 q39 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9)) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q44 q1 q11 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

theorem field_ram [PlaceAPI] (p : HPrime) : (field E).Ram p → (Transfer.Prog.readProp ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => (delta% ρ.2) ∈ E.bad) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p)) := by
  (suffices q0 : ∀ (x4 : Nat.Primes), ∀ (capture : EC.Job E), (@Dvd.dvd ℤ _ (Nat.cast x4.val) (@NumberField.discr ((Job.nf capture).K) ((Job.nf capture).field) (NF.Ram._proof_1 ⟨⟨PUnit.unit, x4⟩, Job.nf capture⟩))) → x4 ∈ E.bad from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q7 : ShelfModel.Stage) => have q12 := (fun (q8 : ShelfModel.Sample → EC.Job E) (q9 : Rep q7 (job E) q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q11 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => Job.nf ρ.2) _ (fixed StationField) _ q10 (@Transfer.tr_std q7 (Type 1) StationField) :); (Transfer.doneBase q7 _ q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type (EC.Job E)) q12 :)
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ E.bad) _ _ q6 :); have q24 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (field E) _ (fun i => Job.nf (q4 i)) q6 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Nat.cast ρ.1.2.val ∣ NumberField.discr ρ.2.K) _ _ q17 :); have q20 := (Transfer.tr_arrow (NF.Ram (field E) p) _ _ _ q18 q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q2 q21) (q4 q21) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q26 :)
      exact Transfer.doneClose _ _ q28); clear p; intro p capture)
  intro h
  by_contra hp
  exact job_unram E _ p hp h

theorem staffed [PlaceAPI] (hc : Calibrates) : Nonempty (Staff E) := by
  obtain ⟨d,hd⟩ := hc
  have h : ∃ t : (field E).kits, (field E).kitCost t ≤
      (2 + hlog (field E).dg + (field E).rd)^d := by
    (suffices q0 : ∀ (capture : EC.Job E), ∃ (t : Kit (Job.nf capture).K), t.cost ≤ (Nat.cast (nat_lit 2) + Real.log (Nat.cast (Module.finrank ℚ (Job.nf capture).K)) + rdLog (Job.nf capture).K) ^ d from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q4 (job E) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q5
          (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => Job.nf ρ.2) _ (fixed StationField) _ q7 (@Transfer.tr_std q4 (Type 1) StationField) :); (Transfer.doneBase q4 _ q8 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type (EC.Job E)) q9 :)
        let q14 := field E
        let q24 := fixed ℝ
        have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q27 := NF.dg q14
        let q28 := 2 + hlog q27
        let q29 := q28 + NF.rd q14
        have q30 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow d q29
        have q31 := @instAddHy._proof_1 ℝ Real.instAdd q28 (NF.rd q14)
        have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q14 _ (fun i =>
          Job.nf (q2 i)) (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Kit ρ.2.K) _ _ q15 :); have q44 := (fun (q17 : Obj.El (NF.kits q14)) (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Kit
          (Job.nf (q2 (q18.run i))).K) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q14 _ (fun i => Job.nf (q2 (q18.run i))) (@Transfer.Prog.models_empty q18.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q11) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx q1 _ _ _ q2 q3 q18))) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits q14) _ q17 _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.kitCost._proof_2 q14 q17) _ q22 :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q24 _ (NF.kitCost q14 q17) _ (fun i => (q19 i).cost) (@Transfer.Prog.models_empty q18.stage) q23 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℝ (Nat.cast 2)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q14) _ q21 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q27 _
          (fun i => Nat.cast (Module.finrank ℚ (Job.nf (q2 (q18.run i))).K)) (@Transfer.Prog.models_empty q18.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q27) _ q34 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (hlog q27) _ (fun i => Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 (q18.run i))).K))) q32 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd 2 (hlog q27)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q28 _ (fun i => Nat.cast 2 + Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 (q18.run i))).K)))
          (@Transfer.Prog.models_empty q18.stage) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.rd._proof_1 q14) _ q21 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (NF.rd q14) _ (fun i => rdLog (Job.nf (q2
          (q18.run i))).K) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q29 _ (fun i => Nat.cast 2 + Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 (q18.run i))).K)) + rdLog (Job.nf (q2 (q18.run i))).K)
          (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q40) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (q29 ^ d :) _ (fun i => (Nat.cast 2 + Real.log (Nat.cast (Module.finrank ℚ
          (Job.nf (q2 (q18.run i))).K)) + rdLog (Job.nf (q2 (q18.run i))).K) ^ d :) q25 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q41) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :) :); have q45 := (@Transfer.tr_ex q1
          (NF.kits q14) (fun i => Kit (Job.nf (q2 i)).K) (fun t => NF.kitCost q14 t ≤ q29 ^ d :) ((fun i t => t.cost ≤ (Nat.cast 2 + Real.log (Nat.cast (Module.finrank ℚ (Job.nf (q2 i)).K)) + rdLog (Job.nf
          (q2 i)).K) ^ d : ((i : ShelfModel.Sample) → Kit (Job.nf (q2 i)).K → Prop)) :) q16 q44 :); have q47 := (Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0 (q2 q46)) :); (Transfer.doneBase q1 _ q47 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q48 :)
        exact Transfer.doneClose _ _ q50); intro capture); exact hd _
  obtain ⟨t,ht⟩ := h
  refine ⟨⟨t,?_, field_rd E, field_ram E⟩⟩
  have h0 : (QS 200).Mod (2 + hlog (field E).dg + (field E).rd) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := 2 + hlog (NF.dg (field E)) + NF.rd (field E)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Q 200
     have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
     let q10 := Tropic.Step.one q6
     have q11 := Tropic.Step.cmp_link q6 (Scale.v (QS 200)) q7 q10 (@And.right _ _ (@QS_cmp _)) q9
     let q13 := Tropic.Step.two q6
     have q14 := Tropic.spot_intro q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) 3 2 39 rfl rfl
     have q15 := Tropic.spot_intro q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) 4 (hlog (NF.dg (field E))) 39 rfl rfl
     have q16 := Tropic.spot_intro q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) 5 (2 + hlog (NF.dg (field E))) 39 rfl rfl
     have q17 := @Eq.refl (Obj.El (fixed ℝ)) (2 + hlog (NF.dg (field E)))
     have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ q16 _ _ (@Tropic.spot_intro q6 _ 2 _ 39 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 39 rfl rfl) rfl)
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 3 _ 39 rfl rfl) q10 _ (@Tropic.spot_intro q6 _ 0 q10 39 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q22 := Tropic.spot_intro q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) 0 q10 39 rfl rfl
     have q23 := Tropic.spot_intro q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) 1 q3 39 rfl rfl
     have q26 := Tropic.checked q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) 39 rfl rfl
     have q32 := Tropic.Mag.ofUnit _ _ (Scale.v (QS 200)) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q22))
     have q33 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ (@Tropic.spot_intro q6 _ 6 q7 39 rfl rfl) q10 _ q22 (@And.right _ _ (@QS_cmp _)) q9 (@Tropic.Mag.rootMark q6 _)) 8
     have q34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q32 7) _ q33
     have q39 := Tropic.spot_intro q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) 2 (NF.rd (field E)) 39 rfl rfl
     have q46 := Tropic.checked q6 (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4
       (fun h => hlog (NF.dg (field E))) fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 1)))))) 39 rfl rfl
     have q48 := fun (q1 : ¬Scale.Mod (QS 200) q3) => have q24 := (Tropic.Step.cmp_z q6 (Scale.v (QS 200)) q3 q10 q1 :); have q28 := (fun (q21 : Tropic.Cmp q6 q13 q3 q10) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q22 q21 q24
       (Tropic.Mag.twoMark q6 (Scale.v (QS 200))) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q1 q11 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q22 q28) 2 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q20) _ q29 :); have q38 := (fun (q31 : Tropic.Cmp q6 q13 q3 (hlog (NF.dg (field E)))) =>
       have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ q13 _ _ q15 _ _ (@Tropic.spot_intro q6 _ 7 _ 39 rfl rfl) (@And.right _ _ (@field_deg E)) (@Tropic.Step.cmp_link q6 q13 q3 _ q31 q24) (Tropic.Mag.twoMark q6 (Scale.v
       (QS 200)))) _ (@Tropic.Mag.weak q6 _ _ q13 q3 _ q23 _ _ q15 q31 q24 (Tropic.Mag.twoMark q6 (Scale.v (QS 200)))) :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofPow q6 _ q7 _
       (@Tropic.spot_intro q6 _ 6 q7 39 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 7 _ 39 rfl rfl) 8 rfl q9)) _ q35 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q1 q11 _ (Tropic.Mag.plus _ _ _ _ q34 _ q36)
       (@Tropic.checked q6 _ _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q42 := (fun (q12 : ¬Tropic.Cmp q6 q13 q3 (NF.rd (field E))) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 4))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q38) (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q39 q12) :); (Tropic.Lin.finish q6
       (({ base := 39, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => NF.rd (field E)) fun h => 2)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hlog (NF.dg (field E)))
       fun h => 2 + hlog (NF.dg (field E))) (Tropic.fork q6 6 (fun h => q7) fun h => J ^ 8)) } : (Tropic.Basis q6)) :) false q3 false (Tropic.Pack.spot (Nat.pow 39 1)) (@Tropic.spot_intro q6 _ 1 q3 39 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4))
       (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q40) 0 (@Tropic.checked q6 _ _ 39 rfl rfl) q24 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q24 :);
       have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ q22 (@field_rd E qi1) q43 (Tropic.Mag.rootMark q6 (Scale.v (QS 200))) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q6 _ _ q13 q3 _ q23 _ _ q39
       (Classical.byContradiction q42) q24 (Tropic.Mag.twoMark q6 (Scale.v (QS 200)))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q1 q11 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
     exact Classical.byContradiction q48)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := NF.kitCost (field E) t
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 200
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Scale.v (QS 200)
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@QS_cmp _)) q8
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q14 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => (2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) fun h => Tropic.Op.sub q5 q2 ((2 + hlog
     (NF.dg (field E)) + NF.rd (field E)) ^ d)) } : (Tropic.Basis q5)) :) 2 ((2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d :) 7 rfl rfl
   have q15 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => (2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) fun h => Tropic.Op.sub q5 q2 ((2 + hlog
     (NF.dg (field E)) + NF.rd (field E)) ^ d)) } : (Tropic.Basis q5)) :) 3 (Tropic.Op.sub q5 q2 ((2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) :) 7 rfl rfl
   have q16 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 ((2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d)) :) (@Tropic.Op.leSub q5 q2 _) ht
   have q26 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => (2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) fun h => Tropic.Op.sub q5 q2 ((2 + hlog
     (NF.dg (field E)) + NF.rd (field E)) ^ d)) } : (Tropic.Basis q5)) :) 0 q10 7 rfl rfl
   have q29 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => (2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) fun h => Tropic.Op.sub q5 q2 ((2 + hlog
     (NF.dg (field E)) + NF.rd (field E)) ^ d)) } : (Tropic.Basis q5)) :) 1 q2 7 rfl rfl
   have q30 := Tropic.checked q5 (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => (2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) fun h => Tropic.Op.sub q5 q2 ((2 + hlog
     (NF.dg (field E)) + NF.rd (field E)) ^ d)) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q32 := fun (q1 : ¬Scale.Mod (QS 200) q2) => have q21 := (fun (q19 : Tropic.Good q5 true true q2) => have q20 := (Tropic.Step.sign_zero q5 q2 (NF.cost_nonneg (field E) t) q19 :); (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q20 :) :);
     have q23 := (fun (q12 : (¬Tropic.Promo q5 true q2 ((2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) :)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q15 q16) :); have q18 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q17 :); (Tropic.Lin.finish q5
     (({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => (2 + hlog (NF.dg (field E)) + NF.rd (field E)) ^ d) fun h => Tropic.Op.sub q5 q2 ((2 + hlog (NF.dg (field E)) + NF.rd
     (field E)) ^ d)) } : (Tropic.Basis q5)) :) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
     (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q18 0
     (@Tropic.checked q5 _ _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q25 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q24 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) :);
     have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q26 (Scale.Mod.pow h0 d) q25 (Tropic.Mag.rootMark q5 q9) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ q9 _ q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q14 q24 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Tropic.Mag.twoMark q5 q9)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q29 q1 q11 _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :)
   exact Classical.byContradiction q32)

end OAI.NumberTheory.RankCircuits.Igneous
