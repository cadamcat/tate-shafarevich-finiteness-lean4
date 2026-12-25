-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Track
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open Real NumberField Module

namespace Kit

variable {K : Type} [Field K] [NumberField K] (k : Kit K)

def surcharge : ℝ := log (finrank ℚ K) + k.cost + 1

theorem surcharge_nonneg : 0 ≤ k.surcharge := by
  have p : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  unfold surcharge; linarith [log_nonneg p,k.nonneg]

theorem size_fwd {x : 𝓞 K} {w : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ exp w) (i : Arch K) :
    ‖i x‖ ≤ exp (k.surcharge + w) := by
  apply (k.arch_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by norm_num))

theorem size_bwd {x : 𝓞 K} {w : ℝ} (h : ∀ i : Arch K, ‖i x‖ ≤ exp w) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ exp (k.surcharge + w) := by
  apply (k.repr_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  simp only [←mul_assoc]
  gcongr
  linarith [add_one_le_exp 1]


theorem size_act {L D : Type} [Fintype L] [Finite D] {A : Matrix D L K} (h : Integral A)
    {x : L → 𝓞 K} {w : ℝ} (hw : ∀ i, |(k.coord L x i : ℝ)| ≤ exp w) (i : D × Arch K) :
    |(k.coord D (Track.act A x) i : ℝ)| ≤ exp (w + rowHt A + 2*k.surcharge) := by
  rw [show w + rowHt A + 2*k.surcharge =
    k.surcharge + (rowHt A + (k.surcharge + w)) by ring]
  obtain ⟨i,r⟩ := i
  apply k.size_bwd (x := Track.act A x i)
  intro s
  have e : ((Track.act A x i : 𝓞 K) : K) = ∑ j, A i j * x j :=
    congrFun (Track.coe_act h x) i
  rw [exp_add, e, map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_rowHt A s i) (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [map_mul,norm_mul]
  gcongr
  exact k.size_fwd (fun b => hw (j,b)) _

end Kit

namespace Params
variable (z : Params)

def overhead : ℝˢ := @Transfer.Prog.read (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                         (set_option backward.isDefEq.respectTransparency false in
                          exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => ℝ) (fun (ρ : @Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                         (set_option backward.isDefEq.respectTransparency false in
                          exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) => @Kit.surcharge (delta% (delta% ρ.1).2).K _ (((fun hpb0 => (by
                         (set_option backward.isDefEq.respectTransparency false in
                          exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.fst.snd⟩)))) : ∀ (ρ : @Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (NF.kits._proof_1 ⟨PUnit.unit, (delta% ρ.2)⟩))), @NumberField (@StationField.K ((delta% (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% (delta% ρ.1).2)).2))) _) ρ) (delta% ρ.2)) (@Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                         (set_option backward.isDefEq.respectTransparency false in
                          exact NF.kits._proof_1 (⟨PUnit.unit, hpb0.snd⟩)))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ)) (NF.kits (delta% z.toAmbient.1)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) (delta% z.toAmbient.2)) (fixed ℝ) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Kit (q2 (q4.run i)).K)
                            (q6 : Rep q4.stage z.kit q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits z.k) _ z.kit _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Kit.surcharge ρ.2) _ (fixed ℝ) _ q8
                            (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                            (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q12 :)
                          exact Transfer.doneClose _ _ q14))

theorem overhead_mod : 0 ≤ z.overhead ∧ z.u.Mod z.overhead := by
  constructor
  · (suffices q0 : ∀ (fld : StationField), ∀ (kit : @Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)), ∀ (L : Type), ℕ → ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
       (nat_lit 0) Zero.toOfNat0) n) → ∀ (K0 : ℝ), (1 ≤ K0) → ∀ (x10 : IsTotallyComplex fld.K), ∀ (x11 : Finite L), ∀ (x12 : Nonempty L), let this : @IsTotallyComplex fld.K fld.field := x10; let this : Finite L := x11;
       let this : Fintype L := @Fintype.ofFinite L this; let this : Nonempty L := x12; @LE.le Real instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real instZero)) (@Kit.surcharge fld.K fld.field (overhead._proof_2 (@Sigma.mk
       (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => StationField) => @Kit ρ.2.K ρ.2.field (overhead._proof_1 ρ)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
       StationField) PUnit.unit fld) kit)) kit) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q65 := fun (q52 : ShelfModel.Stage) => have q63 := (fun (q53 : ShelfModel.Sample → StationField) (q54 : Rep q52 z.k q53) => have q61 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → Kit (q53 (q55.run i)).K)
          (q57 : Rep q55.stage z.kit q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q53 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q54 q55) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits z.k) _ z.kit _ q56 q58 q57 :); have q60 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Kit.surcharge ρ.2) _ (fixed ℝ) _ q59
          (@Transfer.tr_std q55.stage Type ℝ) :); (Transfer.doneBase q55.stage _ q60 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ _ _ q53
          (@Transfer.Prog.models_empty q52) q54)) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) StationField) q63 :)
        have q114 := fun (q1 : ShelfModel.Stage) => have q112 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q110 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q108 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q106 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
          (q9.run i)) => have q104 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage z.L q11) => have q102 := (fun (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) =>
          have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q13 :); have q100 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage z.T q15) => have q98 := (fun (q17 : Reidx q13.stage)
          (q18 : ∀ (i : ShelfModel.Sample), q15 (q17.run i) = q15 (q17.run i)) => have q96 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage z.n q19) => have q94 := (fun (q21 : Reidx q17.stage) (q22 : ∀ (i : ShelfModel.Sample), q19
          (q21.run i) = q19 (q21.run i)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℕ 0) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q19 (q21.run i)) q23 (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q43 := (Rep.reidx
          (Rep.reidx (Rep.reidx q12 q13) q17) q21 :); have q67 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q7 q8 q9) q13) q17) q21 :); have q92 := (fun (q26 : Reidx q21.stage)
          (q27 : ∀ (i : ShelfModel.Sample), 0 < q19 (q21.run (q26.run i))) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q17) q21) q26 :); have q90 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q26.stage z.K0 q28) =>
          have q88 := (fun (q30 : Reidx q26.stage) (q31 : ∀ (i : ShelfModel.Sample), q28 (q30.run i) = q28 (q30.run i)) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
          (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage ℝ 1) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _ (fun i => q28 (q30.run i)) q32 (Rep.reidx q29 q30) :);
          have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q86 := (fun (q35 : Reidx q30.stage) (q36 : ∀ (i : ShelfModel.Sample), 1 ≤ q28 (q30.run (q35.run i))) => have q39 := (Transfer.Prog.models_push _
          (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run i)))))))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
          (Rep.reidx q38 q30) q35) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q39 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q26) q30) q35 :); have q68 := (Rep.reidx (Rep.reidx
          (Rep.reidx q67 q26) q30) q35 :); have q84 := (fun (q41 : Reidx q35.stage) (q42 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run
          (q41.run i))))))))))).K) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run i))))))))
          (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q44 q41) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q45 :); have q82 := (fun (q47 : Reidx q41.stage) (q48 : ∀ (i : ShelfModel.Sample), Finite (q11
          (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run i)))))))))) => have q80 := (fun (q49 : Reidx q47.stage) (q50 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run
          (q41.run (q47.run (q49.run i))))))))))) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std q49.stage ℝ 0) :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run i)))))))))))))
          (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q38 q30) q35) q41) q47) q49) :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q68 q41) q47) q49 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (NF.kits z.k) _ z.kit _ (fun i => q7 (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run i))))))))))) q66 q69 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (overhead z) _ (fun i => Kit.surcharge (q7 (q9.run (q13.run (q17.run (q21.run
          (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run i)))))))))))) q51 q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q72 :);
          have q78 : (∀ (q74 : ShelfModel.Sample), let this := q42 (q47.run (q49.run q74)); let this := q48 (q49.run q74); let this := Fintype.ofFinite (q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run
            (q49.run q74)))))))))); let this := q50 q74; 0 ≤ Kit.surcharge (q7 (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run q74)))))))))))) := (fun (q74 : ShelfModel.Sample) => let q75 := (q30.run
          (q35.run (q41.run (q47.run (q49.run q74)))) :); let q76 := (q17.run (q21.run (q26.run q75)) :); (q0 _ (q7 (q9.run (q13.run q76))) _ (q15 q76) _ (q27 q75) _ (q36 (q41.run (q47.run (q49.run q74)))) (q42 (q47.run (q49.run q74))) (q48
          (q49.run q74)) (q50 q74) :) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q73 q78) :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _
          (Rep.reidx q44 q41) q47)) q80 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q46) q82 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q40 q84 :) :);
          (Transfer.dischargeProof _ _ _ (@And.left _ _ (@Ambient.bound_K0 _)) _ q34 q86 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q29 q29) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q26.stage Type ℝ) q90 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q25 q92 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q94 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q96 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q16 q16) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q13.stage Type ℕ) q100 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q104 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q106 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q108 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q110 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q112 :)
        exact Transfer.doneClose _ _ q114); intro fld kit L T n hn K0 hK _ _ _ _ _ _ _); exact kit.surcharge_nonneg
  have e : z.overhead = hlog z.k.dg + z.k.kitCost z.kit + 1 := by (suffices q0 : ∀ (capture : StationField) (capture_1 : Kit capture.K), Kit.surcharge capture_1 = log (Nat.cast (finrank ℚ capture.K)) + capture_1.cost + 1 from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      let q4 := z.k
                                                                      have q21 := fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → StationField) (q10 : Rep q8 q4 q9) => have q17 := (fun (q11 : Reidx q8)
                                                                        (q12 : (i : ShelfModel.Sample) → Kit (q9 (q11.run i)).K) (q13 : Rep q11.stage z.kit q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                                        (fixed StationField) _ z.k _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _
                                                                        (fun ρ => Kit ρ.2.K) (NF.kits q4) _ z.kit _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Kit.surcharge ρ.2) _ (fixed ℝ) _ q15
                                                                        (@Transfer.tr_std q11.stage Type ℝ) :); (Transfer.doneBase q11.stage _ q16 :) :); (Transfer.discharge _ _ (NF.kits q4) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _
                                                                        (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ _ _ q9 (@Transfer.Prog.models_empty q8) q10)) q17 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 1) StationField) q19 :)
                                                                      let q23 := hlog (NF.dg q4)
                                                                      let q24 := NF.kitCost q4 z.kit
                                                                      let q25 := q23 + q24
                                                                      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q40 := (fun (q5 : Reidx q1)
                                                                        (q6 : (i : ShelfModel.Sample) → Kit (q2 (q5.run i)).K) (q7 : Rep q5.stage z.kit q6) => have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _
                                                                        (@Transfer.Prog.models_push _ _ _ _ _ _ _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                                        (@Rep.reidx q1 _ _ _ q2 q3 q5)) q7) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4 _ (fun i => q2 (q5.run i))
                                                                        (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _ q26 :);
                                                                        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (NF.dg q4) _ (fun i => Nat.cast (finrank ℚ (q2 (q5.run i)).K))
                                                                        (@Transfer.Prog.models_empty q5.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (NF.dg q4)) _ q28 :);
                                                                        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q23 _ (fun i => log (Nat.cast (finrank ℚ (q2 (q5.run i)).K)))
                                                                        (@Transfer.Prog.models_empty q5.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.kitCost._proof_2 q4 z.kit) _
                                                                        (@Transfer.Prog.models_push _ _ _ _ _ _ _ q6 q26 q7) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q24 _ (fun i => (q6 i).cost) q30 q31 :);
                                                                        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ instAdd q23 q24) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _
                                                                        (fun i => log (Nat.cast (finrank ℚ (q2 (q5.run i)).K)) + (q6 i).cost) (@Transfer.Prog.models_empty q5.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q5.stage ℝ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ instAdd q25 1) _ q35 :);
                                                                        have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q5.run q37)) (q6 q37) :); have q39 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (overhead z) _ _ _ q22 q36) q38 :);
                                                                        (Transfer.doneBase q5.stage _ q39 :) :); (Transfer.discharge _ _ (NF.kits q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q42 :)
                                                                      exact Transfer.doneClose _ _ q44); intro capture capture); rfl
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := NF.kitCost z.k z.kit
   let q3 := hlog (NF.dg z.k) + q2 + 1
   have q4 := @instIsStrictOrderedRingHy _ _ _ instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v z.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q9 := Tropic.Step.cmp_link q5 (Scale.v z.sharp) (Scale.v z.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog (NF.dg z.k) + q2)) }) 3
     (hlog (NF.dg z.k)) 11 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog
     (NF.dg z.k) + q2)) }) 2 q2 11 rfl rfl
   have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog (NF.dg z.k) + q2)) }) 4
     (hlog (NF.dg z.k) + q2) 11 rfl rfl
   have q14 := @Eq.refl (Obj.El (fixed ℝ)) (hlog (NF.dg z.k) + q2)
   have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) rfl
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14) _ q15
   have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog
     (NF.dg z.k) + q2)) }) 0 q7 11 rfl rfl
   have q19 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog
     (NF.dg z.k) + q2)) }) 1 q3 11 rfl rfl
   have q21 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog (NF.dg z.k) + q2)) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))))) 11 rfl rfl
   have q34 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog (NF.dg z.k) + q2)) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q36 := fun (q1 : ¬Scale.Mod z.u q3) => have q23 := (fun (q17 : Tropic.Cmp q5 q6 q3 q7) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ q18 q17 (Tropic.Step.cmp_z q5 (Scale.v z.u) q3 q7 q1) (Tropic.Mag.twoMark q5
     (Scale.v z.u)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q1 q9 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Lin.plus q5
     ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog (NF.dg z.k) + q2)) }) false q3 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ false q3 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q18 q23) :);
     have q27 := (fun (q25 : Tropic.Cmp q5 q6 q3 (hlog (NF.dg z.k))) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q1 q9 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q11 q7 _ q18 (@Fits.log_dg _ _ (fits z))
     (@Tropic.Step.cmp_link q5 q6 q3 _ q25 (Tropic.Step.cmp_z q5 (Scale.v z.u) q3 q7 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q3 _ q19 _ _ q11 q25 (Tropic.Step.cmp_z q5 (Scale.v z.u) q3 q7 q1) (Tropic.Mag.twoMark q5
     (Scale.v z.u)))) (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q30 := (fun (q10 : ¬Tropic.Cmp q5 q6 q3 q2) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q11 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q10) :); (Tropic.Lin.finish q5
     ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => hlog (NF.dg z.k)) fun h => hlog (NF.dg z.k) + q2)) }) false q3 true (Tropic.Pack.spot
     (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 0 (@Tropic.checked q5 _ _ 11 rfl rfl)
     (Tropic.Step.cmp_z q5 (Scale.v z.u) q3 q7 q1) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v z.u) q3 q7 q1) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q18
     (Fits.kit (fits z)) q31 (Tropic.Mag.rootMark q5 (Scale.v z.u)) :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q5 _ _ q6 q3 _ q19 q2 _ q12 (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v z.u) q3 q7 q1)
     (Tropic.Mag.twoMark q5 (Scale.v z.u))) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q1 q9 _ q33 q34 :); (Tropic.Mag.finish _ _ q35 :)
   exact Classical.byContradiction q36)


end Params
end OAI.NumberTheory.RankCircuits.Square
