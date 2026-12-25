-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.DeskTheory.Band
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Bands in this project always have two distinct endpoints.
Thickness is strictly positive and **not** quantized. -/
@[ext] structure Stamp extends Band where
  t : ℝ
  t_pos : 0 < t
  b_le : b ≤ 2*a

def Stamp.m (s : Stamp) (n : ℕ) : ℕ := ⌈n * s.t⌉₊

instance : LE Stamp := ⟨fun s v => s.toBand ⊆ v.toBand ∧ s.t ≤ v.t⟩

instance : Inhabited Stamp := ⟨⟨⟨1,2,by norm_num, by norm_num⟩, 1, by norm_num, by norm_num⟩⟩

/-- Internal band. -/
abbrev HB := Hy Band

def HB.a (I : HB) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).a) (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty I) (fixed ℝ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q6 :)
                               exact Transfer.doneClose _ _ q8))
def HB.b (I : HB) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).b) (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty I) (fixed ℝ) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q6 :)
                               exact Transfer.doneClose _ _ q8))
def HB.ell (I : HB) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty I) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q6 :)
                                 exact Transfer.doneClose _ _ q8))

instance : Membership ℝˢ HB := ⟨fun I x => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty I) x)⟩
instance : HasSubset HB := ⟨fun I J => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Band) × Band) (fun ρ => (delta% (delta% ρ.1).2) ⊆ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => Band) (fixed Band)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty I) J)⟩

def HB.mk (a b : ℝˢ) (ha : 0 < a)
  (hab : a < b) : HB := Transfer.Prog.read { ρ : { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) } // (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) } (fun
  (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) } // (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) }) => Band) (fun
  (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) } // (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) }) => {
                                                           a := (delta% (delta% (delta% (delta% ρ.1).1).1).2), b := (delta% (delta% (delta% ρ.1).1).2), pos := ((fun hpb0 => (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             exact @Subtype.property ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ =>
                                                               0 < ρ.1.2) hpb0.val))) : ∀ (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) } // (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) }), OfNat.ofNat (nat_lit 0) < (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ρ, lt := ((fun hpb0 => (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             exact @Subtype.property ({ ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ =>
                                                               ρ.1.1.2 < ρ.1.2) hpb0))) : ∀ (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) } // (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) }), (delta% (delta% (delta% (delta% ρ.1).1).1).2) < (delta% (delta% (delta% ρ.1).1).2)) ρ }) (Transfer.Prog.assumeProof { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2) }) => (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2)) (a < b) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => OfNat.ofNat (nat_lit 0) < (delta% (delta% ρ.1).2)) (OfNat.ofNat (nat_lit 0) < a) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty a) b) ha) hab) (fixed Band) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             let q18 := Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) b
                                                             have q28 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.tr_std q1 ℝ 0) :); have q26 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                               (fixed ℝ) _ a _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q24 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 b q4) =>
                                                               have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 < q2 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q2
                                                               (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ (fun i => q4 (q9.run i)) q11
                                                               (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q22 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q2
                                                               (q9.run (q14.run i)) < q4 (q9.run (q14.run i))) => have q17 := (fun (q16 : ShelfModel.Sample) => q10 (q14.run q16) :); have q19 := (@Transfer.Prog.models_assumeProof q14.stage
                                                               ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) _ q18 ha (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q14.run i))⟩, q4 (q9.run (q14.run i))⟩) q17
                                                               (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q9) q14))
                                                               (@Rep.reidx _ _ _ b _ (Rep.reidx q5 q9) q14)) :); have q20 := (@Transfer.Prog.models_assumeProof q14.stage
                                                               ({ ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ => ρ.1.1.2 < ρ.1.2) (a < b) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                                                               (fun ρ => 0 < ρ.1.2) (0 < a) q18 ha) hab (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q14.run i))⟩, q4 (q9.run (q14.run i))⟩, q10 (q14.run i)⟩) q15 q19 :);
                                                               have q21 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => { a := ρ.1.1.1.2, b := ρ.1.1.2, pos := ρ.1.2, lt := ρ.2 }) _ (fixed Band) _ q20
                                                               (@Transfer.tr_std q14.stage Type Band) :); (Transfer.doneBase q14.stage _ q21 :) :); (Transfer.dischargeProof _ _ _ hab _ q13 q22 :) :);
                                                               (Transfer.dischargeProof _ _ _ ha _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q24 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :)
                                                             exact Transfer.doneClose _ _ q28))
@[simp] theorem HB.a_mk (a b : ℝˢ) (ha : 0 < a)
  (hab : a < b) : (mk a b ha hab).a = a := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : 0 < x5), ∀ (x8 : x5 < x6), @Eq ℝ (@Band.a
                                                 ({ a := x5, b := x6, pos := mk._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩, lt := mk._proof_2 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x5 from (by
                                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                                let q4 := fixed ℝ
                                                                                                have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Band) (q19 : Rep q17 (mk a b ha hab) q18) =>
                                                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (mk a b ha hab) _ q18 (@Transfer.Prog.models_empty q17) q19 :);
                                                                                                  have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q4 _ q20 (@Transfer.tr_std q17 Type ℝ) :);
                                                                                                  (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Band) q22 :)
                                                                                                let q42 := Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty a) b
                                                                                                let q44 := Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) (0 < a) q42 ha
                                                                                                have q53 := fun (q25 : ShelfModel.Stage) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0)
                                                                                                  (@Transfer.Prog.models_empty q25) (@Transfer.tr_std q25 ℝ 0) :); have q51 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q25 a q26) =>
                                                                                                  have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q26 q30 q27 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                  ρ.1.2 < ρ.2) _ _ q31 :); have q49 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q25 b q28) => have q48 := (fun (q33 : Reidx q25)
                                                                                                  (q34 : ∀ (i : ShelfModel.Sample), 0 < q26 (q33.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q26
                                                                                                  (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _
                                                                                                  (fun i => q28 (q33.run i)) q35 (Rep.reidx q29 q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q36 :);
                                                                                                  have q47 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), q26 (q33.run (q38.run i)) < q28 (q33.run (q38.run i))) =>
                                                                                                  have q41 := (fun (q40 : ShelfModel.Sample) => q34 (q38.run q40) :); have q43 := (@Transfer.Prog.models_assumeProof q38.stage
                                                                                                  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) _ q42 ha (fun i => ⟨⟨PUnit.unit, q26 (q33.run (q38.run i))⟩, q28 (q33.run
                                                                                                  (q38.run i))⟩) q41 (@Transfer.Prog.models_push _ _ _ q4 _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ a _ _
                                                                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ a _ (Rep.reidx q27 q33) q38)) (@Rep.reidx _ q4 _ b _ (Rep.reidx q29 q33) q38)) :);
                                                                                                  have q45 := (@Transfer.Prog.models_assumeProof q38.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ =>
                                                                                                  ρ.1.1.2 < ρ.1.2) (a < b) q44 hab (fun i => ⟨⟨⟨PUnit.unit, q26 (q33.run (q38.run i))⟩, q28 (q33.run (q38.run i))⟩, q34
                                                                                                  (q38.run i)⟩) q39 q43 :); have q46 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ =>
                                                                                                  { a := ρ.1.1.1.2, b := ρ.1.1.2, pos := ρ.1.2, lt := ρ.2 }) _ (fixed Band) _ q45 (@Transfer.tr_std q38.stage Type Band) :);
                                                                                                  (Transfer.doneBase q38.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ hab _ q37 q47 :) :);
                                                                                                  (Transfer.dischargeProof _ _ _ ha _ q32 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q49 :) :);
                                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q51 :)
                                                                                                have q71 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0)
                                                                                                  (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q69 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) =>
                                                                                                  have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q7 q3 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                  ρ.1.2 < ρ.2) _ _ q8 :); have q67 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 b q5) => have q66 := (fun (q10 : Reidx q1)
                                                                                                  (q11 : ∀ (i : ShelfModel.Sample), 0 < q2 (q10.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2
                                                                                                  (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _
                                                                                                  (fun i => q5 (q10.run i)) q12 (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :);
                                                                                                  have q65 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q2 (q10.run (q15.run i)) < q5 (q10.run (q15.run i))) =>
                                                                                                  have q55 := (fun (q54 : ShelfModel.Sample) => q11 (q15.run q54) :); have q56 := (@Transfer.Prog.models_assumeProof q15.stage
                                                                                                  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) _ q42 ha (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q15.run i))⟩, q5 (q10.run
                                                                                                  (q15.run i))⟩) q55 (@Transfer.Prog.models_push _ _ _ q4 _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ a _ _
                                                                                                  (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ a _ (Rep.reidx q3 q10) q15)) (@Rep.reidx _ q4 _ b _ (Rep.reidx q6 q10) q15)) :);
                                                                                                  have q57 := (@Transfer.Prog.models_assumeProof q15.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ =>
                                                                                                  ρ.1.1.2 < ρ.1.2) (a < b) q44 hab (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run i))⟩, q5 (q10.run (q15.run i))⟩, q11 (q15.run i)⟩) q16 q56 :);
                                                                                                  have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Band)
                                                                                                  (fixed Band) _ (mk a b ha hab) _ (fun (i : ShelfModel.Sample) => @Band.mk (q2 (q10.run (q15.run i))) (q5 (q10.run (q15.run i))) ((@Subtype.mk
                                                                                                  (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun
                                                                                                  (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) =>
                                                                                                  @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (fun (ρ : @Subtype (@Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT
                                                                                                  (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) => @LT.lt Real Real.instLT ρ.1.1.2 ρ.1.2) (@Subtype.mk (@Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (fun (ρ : @Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT
                                                                                                  (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Real) PUnit.unit (q2
                                                                                                  (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q11
                                                                                                  (@Reidx.run (@Reidx.stage q1 q10) q15 i))) (q16 i)).1.2) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                  (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                  (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) => @LT.lt Real Real.instLT ρ.1.1.2 ρ.1.2) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun
                                                                                                  (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                                                  (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real
                                                                                                  (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Real) PUnit.unit (q2
                                                                                                  (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q11
                                                                                                  (@Reidx.run (@Reidx.stage q1 q10) q15 i))) (q16 i)).2)) (@Transfer.Prog.models_empty q15.stage) q58 :);
                                                                                                  have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q59 :); have q61 := (Transfer.tr_eq _ _ (HB.a
                                                                                                  (mk a b ha hab)) _ _ _ q60 (Rep.reidx (Rep.reidx q3 q10) q15) :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 _ _ (q11 (q15.run q62))
                                                                                                  (q16 q62) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeProof _ _ _ hab _ q14 q65 :) :);
                                                                                                  (Transfer.dischargeProof _ _ _ ha _ q9 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q67 :) :);
                                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q69 :)
                                                                                                exact Transfer.doneClose _ _ q71); clear a b ha hab; intro a b ha hab); rfl
@[simp] theorem HB.b_mk (a b : ℝˢ) (ha : 0 < a)
  (hab : a < b) : (mk a b ha hab).b = b := by (suffices q0 : ∀ (x5 : ℝ), ∀ (x6 : ℝ), ∀ (x7 : 0 < x5), ∀ (x8 : x5 < x6), @Eq ℝ (@Band.b
                                                 ({ a := x5, b := x6, pos := mk._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩, lt := mk._proof_2 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x6 from (by
                                                                                                set_option backward.isDefEq.respectTransparency false in
                                                                                                let q4 := fixed ℝ
                                                                                                have q24 := fun (q17 : ShelfModel.Stage) => have q22 := (fun (q18 : ShelfModel.Sample → Band) (q19 : Rep q17 (mk a b ha hab) q18) =>
                                                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (mk a b ha hab) _ q18 (@Transfer.Prog.models_empty q17) q19 :);
                                                                                                  have q21 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q4 _ q20 (@Transfer.tr_std q17 Type ℝ) :);
                                                                                                  (Transfer.doneBase q17 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Band) q22 :)
                                                                                                let q42 := Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty a) b
                                                                                                let q44 := Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) (0 < a) q42 ha
                                                                                                have q53 := fun (q25 : ShelfModel.Stage) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0)
                                                                                                  (@Transfer.Prog.models_empty q25) (@Transfer.tr_std q25 ℝ 0) :); have q51 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q25 a q26) =>
                                                                                                  have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q26 q30 q27 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                  ρ.1.2 < ρ.2) _ _ q31 :); have q49 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q25 b q28) => have q48 := (fun (q33 : Reidx q25)
                                                                                                  (q34 : ∀ (i : ShelfModel.Sample), 0 < q26 (q33.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q26
                                                                                                  (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _
                                                                                                  (fun i => q28 (q33.run i)) q35 (Rep.reidx q29 q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q36 :);
                                                                                                  have q47 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), q26 (q33.run (q38.run i)) < q28 (q33.run (q38.run i))) =>
                                                                                                  have q41 := (fun (q40 : ShelfModel.Sample) => q34 (q38.run q40) :); have q43 := (@Transfer.Prog.models_assumeProof q38.stage
                                                                                                  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) _ q42 ha (fun i => ⟨⟨PUnit.unit, q26 (q33.run (q38.run i))⟩, q28 (q33.run
                                                                                                  (q38.run i))⟩) q41 (@Transfer.Prog.models_push _ _ _ q4 _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ a _ _
                                                                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ a _ (Rep.reidx q27 q33) q38)) (@Rep.reidx _ q4 _ b _ (Rep.reidx q29 q33) q38)) :);
                                                                                                  have q45 := (@Transfer.Prog.models_assumeProof q38.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ =>
                                                                                                  ρ.1.1.2 < ρ.1.2) (a < b) q44 hab (fun i => ⟨⟨⟨PUnit.unit, q26 (q33.run (q38.run i))⟩, q28 (q33.run (q38.run i))⟩, q34
                                                                                                  (q38.run i)⟩) q39 q43 :); have q46 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ =>
                                                                                                  { a := ρ.1.1.1.2, b := ρ.1.1.2, pos := ρ.1.2, lt := ρ.2 }) _ (fixed Band) _ q45 (@Transfer.tr_std q38.stage Type Band) :);
                                                                                                  (Transfer.doneBase q38.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ hab _ q37 q47 :) :);
                                                                                                  (Transfer.dischargeProof _ _ _ ha _ q32 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q49 :) :);
                                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q51 :)
                                                                                                have q71 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0)
                                                                                                  (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q69 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) =>
                                                                                                  have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q7 q3 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                  ρ.1.2 < ρ.2) _ _ q8 :); have q67 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 b q5) => have q66 := (fun (q10 : Reidx q1)
                                                                                                  (q11 : ∀ (i : ShelfModel.Sample), 0 < q2 (q10.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2
                                                                                                  (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _
                                                                                                  (fun i => q5 (q10.run i)) q12 (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :);
                                                                                                  have q65 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q2 (q10.run (q15.run i)) < q5 (q10.run (q15.run i))) =>
                                                                                                  have q55 := (fun (q54 : ShelfModel.Sample) => q11 (q15.run q54) :); have q56 := (@Transfer.Prog.models_assumeProof q15.stage
                                                                                                  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => 0 < ρ.1.2) _ q42 ha (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q15.run i))⟩, q5 (q10.run
                                                                                                  (q15.run i))⟩) q55 (@Transfer.Prog.models_push _ _ _ q4 _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ a _ _
                                                                                                  (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ q4 _ a _ (Rep.reidx q3 q10) q15)) (@Rep.reidx _ q4 _ b _ (Rep.reidx q6 q10) q15)) :);
                                                                                                  have q57 := (@Transfer.Prog.models_assumeProof q15.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ =>
                                                                                                  ρ.1.1.2 < ρ.1.2) (a < b) q44 hab (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q15.run i))⟩, q5 (q10.run (q15.run i))⟩, q11 (q15.run i)⟩) q16 q56 :);
                                                                                                  have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Band)
                                                                                                  (fixed Band) _ (mk a b ha hab) _ (fun (i : ShelfModel.Sample) => @Band.mk (q2 (q10.run (q15.run i))) (q5 (q10.run (q15.run i))) ((@Subtype.mk
                                                                                                  (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun
                                                                                                  (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) =>
                                                                                                  @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (fun (ρ : @Subtype (@Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT
                                                                                                  (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) => @LT.lt Real Real.instLT ρ.1.1.2 ρ.1.2) (@Subtype.mk (@Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (fun (ρ : @Sigma
                                                                                                  (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT
                                                                                                  (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Real) PUnit.unit (q2
                                                                                                  (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q11
                                                                                                  (@Reidx.run (@Reidx.stage q1 q10) q15 i))) (q16 i)).1.2) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                  (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                  (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) => @LT.lt Real Real.instLT ρ.1.1.2 ρ.1.2) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun
                                                                                                  (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                                                  (ρ : PUnit.{1}) => Real) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real
                                                                                                  (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) (fun
                                                                                                  (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Real) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Real) PUnit.unit (q2
                                                                                                  (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q15 i)))) (q11
                                                                                                  (@Reidx.run (@Reidx.stage q1 q10) q15 i))) (q16 i)).2)) (@Transfer.Prog.models_empty q15.stage) q58 :);
                                                                                                  have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ q59 :); have q61 := (Transfer.tr_eq _ _ (HB.b
                                                                                                  (mk a b ha hab)) _ _ _ q60 (Rep.reidx (Rep.reidx q6 q10) q15) :); have q63 := (fun (q62 : ShelfModel.Sample) => q0 _ _ (q11 (q15.run q62))
                                                                                                  (q16 q62) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeProof _ _ _ hab _ q14 q65 :) :);
                                                                                                  (Transfer.dischargeProof _ _ _ ha _ q9 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q67 :) :);
                                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q69 :)
                                                                                                exact Transfer.doneClose _ _ q71); clear a b ha hab; intro a b ha hab); rfl

theorem HB.ext {I J : HB} (ha : I.a = J.a) (hb : I.b = J.b) : I = J := by (suffices q0 : ∀ {I J : Band}, I.a = J.a → I.b = J.b → I = J from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Band) (q8 : Rep q6 I q7) => have q9 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Band) (fixed Band) _ I _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q9
                                                                                (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Band) q11 :)
                                                                              have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Band) (q18 : Rep q16 J q17) => have q19 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Band) (fixed Band) _ J _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _
                                                                                (fixed ℝ) _ q19 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Band) q21 :)
                                                                              have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Band) (q30 : Rep q28 I q29) => have q31 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Band) (fixed Band) _ I _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _
                                                                                (fixed ℝ) _ q31 (@Transfer.tr_std q28 Type ℝ) :); (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Band) q33 :)
                                                                              have q45 := fun (q38 : ShelfModel.Stage) => have q43 := (fun (q39 : ShelfModel.Sample → Band) (q40 : Rep q38 J q39) => have q41 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Band) (fixed Band) _ J _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _
                                                                                (fixed ℝ) _ q41 (@Transfer.tr_std q38 Type ℝ) :); (Transfer.doneBase q38 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Band) q43 :)
                                                                              have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q14 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Band) (fixed Band) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (Transfer.doneClose _ _ q13) _ q14 :); have q58 := (fun (q4 : ShelfModel.Sample → Band) (q5 : Rep q1 J q4) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Band) (fixed Band) _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :);
                                                                                have q56 := (fun (q26 : Reidx q1) (q27 : ∀ (i : ShelfModel.Sample), (q2 (q26.run i)).a = (q4 (q26.run i)).a) => have q36 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Band) (fixed Band) _ I _ (fun i => q2 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q3 q26) :);
                                                                                have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q36 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ J _
                                                                                (fun i => q4 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q5 q26) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (Transfer.doneClose _ _ q45) _ q46 :); have q54 := (fun (q48 : Reidx q26.stage) (q49 : ∀ (i : ShelfModel.Sample), (q2 (q26.run (q48.run i))).b = (q4 (q26.run
                                                                                (q48.run i))).b) => have q50 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q26) q48) (Rep.reidx (Rep.reidx q5 q26) q48) :); have q52 := (fun
                                                                                (q51 : ShelfModel.Sample) => q0 (q27 (q48.run q51)) (q49 q51) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q50 q52) :) :);
                                                                                (Transfer.dischargeProof _ _ _ hb _ (Transfer.tr_eq _ _ (b I) (b J) _ _ q37 q47) q54 :) :); (Transfer.dischargeProof _ _ _ ha _ (Transfer.tr_eq _ _ (a I)
                                                                                (a J) _ _ q15 q25) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q58 :) :);
                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q60 :)
                                                                              exact Transfer.doneClose _ _ q62); clear I J ha hb; intro I J ha hb); exact Band.ext ha hb

theorem HB.a_pos (I : HB) : 0 < I.a := by (suffices q0 : ∀ (I : Band), 0 < I.a from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Band) (q7 : Rep q5 I q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q6
                                                (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Band) q10 :)
                                              have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                have q19 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a I) _ (fun i => (q2 i).a) q4 q14 :);
                                                have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :);
                                                (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q19 :)
                                              exact Transfer.doneClose _ _ q21); clear I; intro I); exact I.pos
theorem HB.b_pos (I : HB) : 0 < I.b := by (suffices q0 : ∀ (I : Band), 0 < I.b from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Band) (q7 : Rep q5 I q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q6
                                                (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Band) q10 :)
                                              have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                have q19 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (b I) _ (fun i => (q2 i).b) q4 q14 :);
                                                have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :);
                                                (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q19 :)
                                              exact Transfer.doneClose _ _ q21); clear I; intro I); exact I.pos'
theorem HB.ell_pos (I : HB) : 0 < I.ell := by (suffices q0 : ∀ (I : Band), 0 < Band.ell I from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Band) (q7 : Rep q5 I q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Band)
                                                    (fixed Band) _ I _ q6 (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :);
                                                    (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Band) q10 :)
                                                  have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                                    have q19 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                    (fixed ℝ) _ (ell I) _ (fun i => Band.ell (q2 i)) q4 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun
                                                    (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q19 :)
                                                  exact Transfer.doneClose _ _ q21); clear I; intro I); exact I.ell_pos

theorem HB.mem {I : HB} {x : ℝˢ} : x ∈ I ↔ I.a < x ∧ x < I.b := by (suffices q0 : ∀ {I : Band} {x : ℝ}, x ∈ I ↔ I.a < x ∧ x < I.b from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → Band) (q11 : Rep q9 I q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ I _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q12
                                                                         (@Transfer.tr_std q9 Type ℝ) :); (Transfer.doneBase q9 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Band) q14 :)
                                                                       have q29 := fun (q22 : ShelfModel.Stage) => have q27 := (fun (q23 : ShelfModel.Sample → Band) (q24 : Rep q22 I q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ I _ q23 (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q25
                                                                         (@Transfer.tr_std q22 Type ℝ) :); (Transfer.doneBase q22 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type Band) q27 :)
                                                                       have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Band)
                                                                         (fixed Band) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q16) _ q6 :);
                                                                         have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a I) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q17 :);
                                                                         have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q6 :); have q37 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) =>
                                                                         have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q7 :);
                                                                         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q18 q5 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :);
                                                                         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                         (fixed ℝ) _ (b I) _ (fun i => (q2 i).b) q21 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q31 :); have q33 := (Transfer.tr_iff _ _ _ _ q8
                                                                         (Transfer.tr_and _ _ _ _ q20 q32) :); have q35 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 q34) (q4 q34) :); (Transfer.doneBase q1 _
                                                                         (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q39 :)
                                                                       exact Transfer.doneClose _ _ q41); clear I x; intro I x); rfl
theorem HB.subset {I J : HB} : I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b := by (suffices q0 : ∀ {I J : Band}, I ⊆ J ↔ J.a ≤ I.a ∧ I.b ≤ J.b from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → Band) (q11 : Rep q9 J q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ J _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q12
                                                                         (@Transfer.tr_std q9 Type ℝ) :); (Transfer.doneBase q9 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Band) q14 :)
                                                                       have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Band) (q22 : Rep q20 I q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ I _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q23
                                                                         (@Transfer.tr_std q20 Type ℝ) :); (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Band) q25 :)
                                                                       have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Band) (q33 : Rep q31 I q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ I _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q34
                                                                         (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Band) q36 :)
                                                                       have q48 := fun (q41 : ShelfModel.Stage) => have q46 := (fun (q42 : ShelfModel.Sample → Band) (q43 : Rep q41 J q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ J _ q42 (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q44
                                                                         (@Transfer.tr_std q41 Type ℝ) :); (Transfer.doneBase q41 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Band) q46 :)
                                                                       have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Band)
                                                                         (fixed Band) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q6 :);
                                                                         have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q6 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (b I) _ (fun i =>
                                                                         (q2 i).b) (@Transfer.Prog.models_empty q1) q39 :); have q56 := (fun (q4 : ShelfModel.Sample → Band) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _
                                                                         (fun ρ => Band) (fixed Band) _ J _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ⊆ ρ.2) _ _ q7 :); have q17 := (Transfer.Prog.models_push _
                                                                         (fun ρ => Band) (fixed Band) _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q16) _ q17 :);
                                                                         have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a J) _ (fun i => (q4 i).a) (@Transfer.Prog.models_empty q1) q18 :);
                                                                         have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a I) _ (fun i => (q2 i).a) q19 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                         ρ.1.2 ≤ ρ.2) _ _ q29 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q17 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                         (fixed ℝ) _ (b J) _ (fun i => (q4 i).b) q40 q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q52 := (Transfer.tr_iff _ _ _ _ q8
                                                                         (Transfer.tr_and _ _ _ _ q30 q51) :); have q54 := (fun (q53 : ShelfModel.Sample) => @q0 (q2 q53) (q4 q53) :); (Transfer.doneBase q1 _
                                                                         (Transfer.finish _ _ q52 q54) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q56 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q58 :)
                                                                       exact Transfer.doneClose _ _ q60); clear I J; intro I J); exact Band.subset_iff

theorem HB.lt (I : HB) : I.a < I.b := by (suffices q0 : ∀ (I : Band), I.a < I.b from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Band) (q6 : Rep q4 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q5
                                               (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Band) q9 :)
                                             have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Band) (q17 : Rep q15 I q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Band)
                                               (fixed Band) _ I _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q18 (@Transfer.tr_std q15 Type ℝ) :);
                                               (Transfer.doneBase q15 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Band) q20 :)
                                             have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                               (a I) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q13 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q12 :);
                                               have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (b I) _ (fun i => (q2 i).b) q14 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :);
                                               have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q28 :)
                                             exact Transfer.doneClose _ _ q30); clear I; intro I); exact I.lt
def HB.Apart (I J : HB) := I.b ≤ J.a ∨ J.b ≤ I.a

def HB.scale (I : HB) (c : ℝˢ) : HB := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => Band) (fun ρ => Band.scale (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty I) c) (fixed Band) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ I _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 c q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ q4 q6 q5 :);
                                              have q8 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => Band.scale ρ.1.2 ρ.2) _ (fixed Band) _ q7 (@Transfer.tr_std q1 Type Band) :); (Transfer.doneBase q1 _ q8 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q11 :)
                                            exact Transfer.doneClose _ _ q13))

/-- Slot. Symbols:
* `.I` band; `.a`,`.b` frequencies; `.ell` log-length.
* `.t` thickness (not quantized).
* `.m n` order, ceiling of n times thickness.
* `.mu` length, `.nu` horizontal length.
* `.Apart` for interiors disjoint; `≤` for thickness and band restriction.
-/
abbrev Slot := Hy Stamp

namespace Slot

def I (s : Slot) : HB := Transfer.Prog.read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => (delta% ρ.2).toBand) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) (fixed Band) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q4 (@Transfer.tr_std q1 Type Band) :); (Transfer.doneBase q1 _ q5 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q6 :)
                              exact Transfer.doneClose _ _ q8))
def t (s : Slot) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).t) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) (fixed ℝ) (by
                             (set_option backward.isDefEq.respectTransparency false in
                              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q6 :)
                              exact Transfer.doneClose _ _ q8))
abbrev a (s : Slot) := s.I.a
abbrev b (s : Slot) := s.I.b
abbrev ell (s : Slot) := s.I.ell

def mu (s : Slot) : ℝˢ := s.t * s.ell
def nu (s : Slot) : ℝˢ := s.t * (s.a⁻¹ - s.b⁻¹)
def m (s : Slot) (n : ℕˢ) : ℕˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stamp) × ℕ) (fun ρ => ℕ) (fun ρ => Stamp.m (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) n) (fixed ℕ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :);
                                         have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stamp.m ρ.1.2 ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                         (@Transfer.tr_std q1 Type ℕ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q11 :)
                                       exact Transfer.doneClose _ _ q13))

instance : LE Slot := ⟨fun s v => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Stamp) × Stamp) (fun ρ => (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => Stamp) (fixed Stamp)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty s) v)⟩
def Apart (s v : Slot) : Prop := s.I.Apart v.I

instance : Inhabited Slot := ⟨std default⟩

variable (s : Slot)

/-- Moderate slot parameters. May have tiny thickness or log-length. -/
def Mod (g : Scale) (s : Slot) := g.Mod s.a ∧ g.Mod s.a⁻¹ ∧ g.Mod s.t

/-- Moderate with positive length in residue. -/
def Good (g : Scale) (s : Slot) := Mod g s ∧ g.Mod s.t⁻¹ ∧ g.Mod s.ell⁻¹

/-- Scale of slot self-cost, uniformly finite even on very narrow bands. -/
def self (s : Slot) := s.t * s.nu * hlog (2/s.ell)

def mk (J : HB) (t : ℝˢ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : Slot := @Transfer.Prog.read ({ ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) } // (delta% (delta% (delta% ρ.1).1).2).b ≤ Nat.cast
                                                                                           (nat_lit 2) * (delta% (delta% (delta% ρ.1).1).2).a }) (fun ρ => Stamp) (fun
  (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) } // (delta% (delta% (delta% ρ.1).1).2).b ≤ Nat.cast (nat_lit 2) * (delta% (delta% (delta% ρ.1).1).2).a }) => @Stamp.mk
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ =>
                                                                         0 < ρ.2) hpb0.val))) : ∀ (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) } // (delta% (delta% (delta% ρ.1).1).2).b ≤ Nat.cast (nat_lit 2) * (delta% (delta% (delta% ρ.1).1).2).a }), OfNat.ofNat (nat_lit 0) < (delta% (delta% (delta% ρ.1).1).2)) ρ) (((fun hpb0 => (by
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       exact @Subtype.property ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ =>
                                                                         ρ.1.1.2.b ≤ Nat.cast 2 * ρ.1.1.2.a) hpb0))) : ∀ (ρ : { ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) } // (delta% (delta% (delta% ρ.1).1).2).b ≤ Nat.cast (nat_lit 2) * (delta% (delta% (delta% ρ.1).1).2).a }), (delta% (delta% (delta% (delta% ρ.1).1).1).2).b ≤ Nat.cast (nat_lit 2) * (delta% (delta% (delta% (delta% ρ.1).1).1).2).a) ρ)) (@Transfer.Prog.assumeProof ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < (delta% ρ.2) }) => (delta% (delta% (delta% ρ.1).1).2).b ≤ Nat.cast (nat_lit 2) * (delta% (delta% (delta% ρ.1).1).2).a) (@LE.le (Obj.El (fixed ℝ)) _ (HB.b J) (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@OfNat.ofNat (Obj.El (fixed ℝ)) (nat_lit 2) (@instOfNatAtLeastTwo (Obj.El (fixed ℝ)) (nat_lit 2) _ (by
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       exact @Nat.instAtLeastTwoHAddOfNat _
                                                                         (@Nat.instNeZeroSucc 0))))) (HB.a J))) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => 0 < (delta% ρ.2)) (0 < t) (Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty J) t) ht) h) (fixed Stamp) (by
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       have q18 := fun (q11 : ShelfModel.Stage) => have q16 := (fun (q12 : ShelfModel.Sample → Band) (q13 : Rep q11 J q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ J _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q14
                                                                         (@Transfer.tr_std q11 Type ℝ) :); (Transfer.doneBase q11 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Band) q16 :)
                                                                       have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q31 := fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → Band) (q26 : Rep q24 J q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ J _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q27
                                                                         (@Transfer.tr_std q24 Type ℝ) :); (Transfer.doneBase q24 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Band) q29 :)
                                                                       let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Band) (fixed Band) Transfer.Prog.empty J) t
                                                                       have q51 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                         (@Transfer.tr_std q1 ℝ 0) :); have q49 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 J q2) => have q47 := (fun (q4 : ShelfModel.Sample → ℝ)
                                                                         (q5 : Rep q1 t q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                         ρ.1.2 < ρ.2) _ _ q7 :); have q46 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 < q4 (q9.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Band) (fixed Band) _ J _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (Transfer.doneClose _ _ q18) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.b J) _ (fun i => (q2 (q9.run i)).b)
                                                                         (@Transfer.Prog.models_empty q9.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2)
                                                                         (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℝ (Nat.cast 2)) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (Transfer.doneClose _ _ q31) _ q19 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.a J) _ (fun i => (q2 (q9.run i)).a) q23 q32 :);
                                                                         have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (HB.a J)) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                         (fixed ℝ) _ (2 * HB.a J) _ (fun i => Nat.cast 2 * (q2 (q9.run i)).a) q21 q34 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :);
                                                                         have q45 := (fun (q37 : Reidx q9.stage) (q38 : ∀ (i : ShelfModel.Sample), (q2 (q9.run (q37.run i))).b ≤ Nat.cast 2 * (q2 (q9.run (q37.run i))).a) => have q40 := (fun
                                                                         (q39 : ShelfModel.Sample) => q10 (q37.run q39) :); have q42 := (@Transfer.Prog.models_assumeProof q37.stage ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ =>
                                                                         0 < ρ.2) _ q41 ht (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q37.run i))⟩, q4 (q9.run (q37.run i))⟩) q40 (@Transfer.Prog.models_push _ _ _ _ _ t _ _
                                                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (Rep.reidx q3 q9) q37)) (@Rep.reidx _ _ _ t _
                                                                         (@Rep.reidx q1 _ _ t q4 q5 q9) q37)) :); have q43 := (@Transfer.Prog.models_assumeProof q37.stage
                                                                         ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => ρ.1.1.2.b ≤ Nat.cast 2 * ρ.1.1.2.a) (HB.b J ≤ 2 * HB.a J)
                                                                         (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => 0 < ρ.2) (0 < t) q41 ht) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q37.run i))⟩, q4 (q9.run
                                                                         (q37.run i))⟩, q10 (q37.run i)⟩) q38 q42 :); have q44 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
                                                                         { toBand := ρ.1.1.1.2, t := ρ.1.1.2, t_pos := ρ.1.2, b_le := ρ.2 }) _ (fixed Stamp) _ q43 (@Transfer.tr_std q37.stage Type Stamp) :);
                                                                         (Transfer.doneBase q37.stage _ q44 :) :); (Transfer.dischargeProof _ _ _ h _ q36 q45 :) :); (Transfer.dischargeProof _ _ _ ht _ q8 q46 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q49 :)
                                                                       exact Transfer.doneClose _ _ q51))

@[simp] theorem I_mk (J : HB) (t : ℝˢ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : (mk J t ht h).I = J := by (suffices q0 : ∀ (x5 : Band), ∀ (x6 : ℝ), ∀ (x7 : 0 < x6), ∀ (x8 : x5.b ≤ Nat.cast (nat_lit 2) * x5.a), @Eq Band (@Stamp.toBand
                                                                                                     ({ toBand := x5, t := x6, t_pos := mk._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩, b_le := mk._proof_2
                                                                                                          ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x5 from (by
                                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q4 := fixed Band
                                                                                                      let q7 := fixed ℝ
                                                                                                      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Band) (q15 : Rep q13 J q14) =>
                                                                                                        have q16 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ q14 (@Transfer.Prog.models_empty q13) q15 :);
                                                                                                        have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q7 _ q16 (@Transfer.tr_std q13 Type ℝ) :);
                                                                                                        (Transfer.doneBase q13 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Band) q18 :)
                                                                                                      have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                      have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Band) (q28 : Rep q26 J q27) =>
                                                                                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ q27 (@Transfer.Prog.models_empty q26) q28 :);
                                                                                                        have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q7 _ q29 (@Transfer.tr_std q26 Type ℝ) :);
                                                                                                        (Transfer.doneBase q26 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Band) q31 :)
                                                                                                      let q37 := 2 * HB.a J
                                                                                                      have q49 := fun (q42 : ShelfModel.Stage) => have q47 := (fun (q43 : ShelfModel.Sample → Stamp) (q44 : Rep q42 (mk J t ht h) q43) =>
                                                                                                        have q45 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (mk J t ht h) _ q43 (@Transfer.Prog.models_empty q42) q44 :);
                                                                                                        have q46 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ q4 _ q45 (@Transfer.tr_std q42 Type Band) :);
                                                                                                        (Transfer.doneBase q42 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Stamp) q47 :)
                                                                                                      let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                        Band) q4 Transfer.Prog.empty J) t
                                                                                                      let q74 := Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => 0 < ρ.2) (0 < t) q72 ht
                                                                                                      have q83 := fun (q50 : ShelfModel.Stage) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0)
                                                                                                        (@Transfer.Prog.models_empty q50) (@Transfer.tr_std q50 ℝ 0) :); have q81 := (fun (q51 : ShelfModel.Sample → Band)
                                                                                                        (q52 : Rep q50 J q51) => have q79 := (fun (q53 : ShelfModel.Sample → ℝ) (q54 : Rep q50 t q53) =>
                                                                                                        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ q53 q55 q54 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                        ρ.1.2 < ρ.2) _ _ q56 :); have q78 := (fun (q58 : Reidx q50) (q59 : ∀ (i : ShelfModel.Sample), 0 < q53 (q58.run i)) =>
                                                                                                        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HB.b J) _ (fun i => (q51 (q58.run i)).b)
                                                                                                        (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (Transfer.doneClose _ _ q20) _
                                                                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx q50 q4 _ J q51 q52 q58))) :);
                                                                                                        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q58.stage)
                                                                                                        (@Transfer.tr_std q58.stage ℝ (Nat.cast 2)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HB.a J) _ (fun i => (q51
                                                                                                        (q58.run i)).a) q61 (@Transfer.Prog.rep_read _ _ _ _ _ q7 (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _
                                                                                                        (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx q50 q4 _ J q51 q52 q58))) :);
                                                                                                        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (HB.a J)) _ q62 :);
                                                                                                        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q37 _ (fun i => Nat.cast 2 * (q51 (q58.run i)).a) q60 q63 :);
                                                                                                        have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :); have q77 := (fun (q66 : Reidx q58.stage)
                                                                                                        (q67 : ∀ (i : ShelfModel.Sample), (q51 (q58.run (q66.run i))).b ≤ Nat.cast 2 * (q51 (q58.run (q66.run i))).a) => have q69 := (fun
                                                                                                        (q68 : ShelfModel.Sample) => q59 (q66.run q68) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ (fun i => q51
                                                                                                        (q58.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q52 q58) q66) :);
                                                                                                        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ (fun i => q53 (q58.run (q66.run i))) q70 (Rep.reidx
                                                                                                        (Rep.reidx q54 q58) q66) :); have q73 := (@Transfer.Prog.models_assumeProof q66.stage ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ =>
                                                                                                        0 < ρ.2) _ q72 ht (fun i => ⟨⟨PUnit.unit, q51 (q58.run (q66.run i))⟩, q53 (q58.run (q66.run i))⟩) q69 q71 :);
                                                                                                        have q75 := (@Transfer.Prog.models_assumeProof q66.stage ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
                                                                                                        (fun ρ => ρ.1.1.2.b ≤ Nat.cast 2 * ρ.1.1.2.a) (HB.b J ≤ q37) q74 h (fun i => ⟨⟨⟨PUnit.unit, q51 (q58.run (q66.run i))⟩, q53 (q58.run
                                                                                                        (q66.run i))⟩, q59 (q66.run i)⟩) q67 q73 :); have q76 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
                                                                                                        { toBand := ρ.1.1.1.2, t := ρ.1.1.2, t_pos := ρ.1.2, b_le := ρ.2 }) _ (fixed Stamp) _ q75 (@Transfer.tr_std q66.stage Type Stamp) :);
                                                                                                        (Transfer.doneBase q66.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ h _ q65 q77 :) :);
                                                                                                        (Transfer.dischargeProof _ _ _ ht _ q57 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℝ) q79 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Band) q81 :)
                                                                                                      have q101 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0)
                                                                                                        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q99 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 J q2) =>
                                                                                                        have q97 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 t q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q7 _ t _ q5 q8 q6 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q96 := (fun (q11 : Reidx q1)
                                                                                                        (q12 : ∀ (i : ShelfModel.Sample), 0 < q5 (q11.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ (fun i => q2
                                                                                                        (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (Transfer.doneClose _ _ q20) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HB.b J) _ (fun i => (q2
                                                                                                        (q11.run i)).b) (@Transfer.Prog.models_empty q11.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 2 _ (fun i =>
                                                                                                        Nat.cast 2) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 2)) :);
                                                                                                        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q21 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q7 _ (HB.a J) _ (fun i => (q2 (q11.run i)).a) q25 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (@instMulHy._proof_1 ℝ Real.instMul 2 (HB.a J)) _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q37 _ (fun i =>
                                                                                                        Nat.cast 2 * (q2 (q11.run i)).a) q23 q36 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :);
                                                                                                        have q95 := (fun (q40 : Reidx q11.stage) (q41 : ∀ (i : ShelfModel.Sample), (q2 (q11.run (q40.run i))).b ≤ Nat.cast 2 * (q2 (q11.run
                                                                                                        (q40.run i))).a) => have q85 := (fun (q84 : ShelfModel.Sample) => q12 (q40.run q84) :);
                                                                                                        have q86 := (@Transfer.Prog.models_assumeProof q40.stage ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => 0 < ρ.2) _ q72 ht (fun i =>
                                                                                                        ⟨⟨PUnit.unit, q2 (q11.run (q40.run i))⟩, q5 (q11.run (q40.run i))⟩) q85 (@Transfer.Prog.models_push _ _ _ q7 _ t _ _
                                                                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ J _
                                                                                                        (Rep.reidx q3 q11) q40)) (@Rep.reidx _ q7 _ t _ (@Rep.reidx q1 q7 _ t q5 q6 q11) q40)) :);
                                                                                                        have q87 := (@Transfer.Prog.models_assumeProof q40.stage ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
                                                                                                        (fun ρ => ρ.1.1.2.b ≤ Nat.cast 2 * ρ.1.1.2.a) (HB.b J ≤ q37) q74 h (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q40.run i))⟩, q5 (q11.run
                                                                                                        (q40.run i))⟩, q12 (q40.run i)⟩) q41 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ q87 :);
                                                                                                        have q89 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (mk J t ht h) _ (fun (i : ShelfModel.Sample) => @Stamp.mk (q2
                                                                                                        (q11.run (q40.run i))) (q5 (q11.run (q40.run i))) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) => @LE.le Real Real.instLE ρ.1.1.2.b (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
                                                                                                        (@Nat.cast Real Real.instNatCast (nat_lit 2)) ρ.1.1.2.a)) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) (fun (ρ : @Sigma PUnit.{1} fun
                                                                                                        (ρ : PUnit.{1}) => Band) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Band) PUnit.unit (q2 (@Reidx.run q1 q11 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i)))) (q5 (@Reidx.run q1 q11 (@Reidx.run (@Reidx.stage q1 q11) q40 i)))) (q12 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i))) (q41 i)).1.2) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) => @LE.le Real Real.instLE ρ.1.1.2.b (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
                                                                                                        (@Nat.cast Real Real.instNatCast (nat_lit 2)) ρ.1.1.2.a)) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) (fun (ρ : @Sigma PUnit.{1} fun
                                                                                                        (ρ : PUnit.{1}) => Band) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Band) PUnit.unit (q2 (@Reidx.run q1 q11 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i)))) (q5 (@Reidx.run q1 q11 (@Reidx.run (@Reidx.stage q1 q11) q40 i)))) (q12 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i))) (q41 i)).2)) (@Transfer.Prog.models_empty q40.stage) q88 :);
                                                                                                        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q89 :); have q91 := (Transfer.tr_eq _ _ (I
                                                                                                        (mk J t ht h)) _ _ _ q90 (Rep.reidx (Rep.reidx q3 q11) q40) :); have q93 := (fun (q92 : ShelfModel.Sample) => q0 _ _ (q12 (q40.run q92))
                                                                                                        (q41 q92) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q91 q93) :) :); (Transfer.dischargeProof _ _ _ h _ q39 q95 :) :);
                                                                                                        (Transfer.dischargeProof _ _ _ ht _ q10 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q97 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q99 :)
                                                                                                      exact Transfer.doneClose _ _ q101); clear J t ht h; intro J t ht h); rfl
@[simp] theorem t_mk (J : HB) (t : ℝˢ) (ht : 0 < t) (h : J.b ≤ 2*J.a) : (mk J t ht h).t = t := by (suffices q0 : ∀ (x5 : Band), ∀ (x6 : ℝ), ∀ (x7 : 0 < x6), ∀ (x8 : x5.b ≤ Nat.cast (nat_lit 2) * x5.a), @Eq ℝ (@Stamp.t
                                                                                                     ({ toBand := x5, t := x6, t_pos := mk._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩, b_le := mk._proof_2
                                                                                                          ⟨⟨⟨⟨PUnit.unit, x5⟩, x6⟩, x7⟩, x8⟩ })) x6 from (by
                                                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q4 := fixed Band
                                                                                                      let q7 := fixed ℝ
                                                                                                      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Band) (q15 : Rep q13 J q14) =>
                                                                                                        have q16 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ q14 (@Transfer.Prog.models_empty q13) q15 :);
                                                                                                        have q17 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q7 _ q16 (@Transfer.tr_std q13 Type ℝ) :);
                                                                                                        (Transfer.doneBase q13 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Band) q18 :)
                                                                                                      have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                      have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Band) (q28 : Rep q26 J q27) =>
                                                                                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ q27 (@Transfer.Prog.models_empty q26) q28 :);
                                                                                                        have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q7 _ q29 (@Transfer.tr_std q26 Type ℝ) :);
                                                                                                        (Transfer.doneBase q26 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Band) q31 :)
                                                                                                      let q37 := 2 * HB.a J
                                                                                                      have q49 := fun (q42 : ShelfModel.Stage) => have q47 := (fun (q43 : ShelfModel.Sample → Stamp) (q44 : Rep q42 (mk J t ht h) q43) =>
                                                                                                        have q45 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (mk J t ht h) _ q43 (@Transfer.Prog.models_empty q42) q44 :);
                                                                                                        have q46 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _ q7 _ q45 (@Transfer.tr_std q42 Type ℝ) :);
                                                                                                        (Transfer.doneBase q42 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Stamp) q47 :)
                                                                                                      let q72 := Transfer.Prog.push ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                        Band) q4 Transfer.Prog.empty J) t
                                                                                                      let q74 := Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => 0 < ρ.2) (0 < t) q72 ht
                                                                                                      have q83 := fun (q50 : ShelfModel.Stage) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0)
                                                                                                        (@Transfer.Prog.models_empty q50) (@Transfer.tr_std q50 ℝ 0) :); have q81 := (fun (q51 : ShelfModel.Sample → Band)
                                                                                                        (q52 : Rep q50 J q51) => have q79 := (fun (q53 : ShelfModel.Sample → ℝ) (q54 : Rep q50 t q53) =>
                                                                                                        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ q53 q55 q54 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                                        ρ.1.2 < ρ.2) _ _ q56 :); have q78 := (fun (q58 : Reidx q50) (q59 : ∀ (i : ShelfModel.Sample), 0 < q53 (q58.run i)) =>
                                                                                                        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HB.b J) _ (fun i => (q51 (q58.run i)).b)
                                                                                                        (@Transfer.Prog.models_empty q58.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (Transfer.doneClose _ _ q20) _
                                                                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx q50 q4 _ J q51 q52 q58))) :);
                                                                                                        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q58.stage)
                                                                                                        (@Transfer.tr_std q58.stage ℝ (Nat.cast 2)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HB.a J) _ (fun i => (q51
                                                                                                        (q58.run i)).a) q61 (@Transfer.Prog.rep_read _ _ _ _ _ q7 (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _
                                                                                                        (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx q50 q4 _ J q51 q52 q58))) :);
                                                                                                        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (HB.a J)) _ q62 :);
                                                                                                        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q37 _ (fun i => Nat.cast 2 * (q51 (q58.run i)).a) q60 q63 :);
                                                                                                        have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :); have q77 := (fun (q66 : Reidx q58.stage)
                                                                                                        (q67 : ∀ (i : ShelfModel.Sample), (q51 (q58.run (q66.run i))).b ≤ Nat.cast 2 * (q51 (q58.run (q66.run i))).a) => have q69 := (fun
                                                                                                        (q68 : ShelfModel.Sample) => q59 (q66.run q68) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ (fun i => q51
                                                                                                        (q58.run (q66.run i))) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx (Rep.reidx q52 q58) q66) :);
                                                                                                        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ t _ (fun i => q53 (q58.run (q66.run i))) q70 (Rep.reidx
                                                                                                        (Rep.reidx q54 q58) q66) :); have q73 := (@Transfer.Prog.models_assumeProof q66.stage ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ =>
                                                                                                        0 < ρ.2) _ q72 ht (fun i => ⟨⟨PUnit.unit, q51 (q58.run (q66.run i))⟩, q53 (q58.run (q66.run i))⟩) q69 q71 :);
                                                                                                        have q75 := (@Transfer.Prog.models_assumeProof q66.stage ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
                                                                                                        (fun ρ => ρ.1.1.2.b ≤ Nat.cast 2 * ρ.1.1.2.a) (HB.b J ≤ q37) q74 h (fun i => ⟨⟨⟨PUnit.unit, q51 (q58.run (q66.run i))⟩, q53 (q58.run
                                                                                                        (q66.run i))⟩, q59 (q66.run i)⟩) q67 q73 :); have q76 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
                                                                                                        { toBand := ρ.1.1.1.2, t := ρ.1.1.2, t_pos := ρ.1.2, b_le := ρ.2 }) _ (fixed Stamp) _ q75 (@Transfer.tr_std q66.stage Type Stamp) :);
                                                                                                        (Transfer.doneBase q66.stage _ q76 :) :); (Transfer.dischargeProof _ _ _ h _ q65 q77 :) :);
                                                                                                        (Transfer.dischargeProof _ _ _ ht _ q57 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℝ) q79 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Band) q81 :)
                                                                                                      have q101 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0)
                                                                                                        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q99 := (fun (q2 : ShelfModel.Sample → Band) (q3 : Rep q1 J q2) =>
                                                                                                        have q97 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 t q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q7 _ t _ q5 q8 q6 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q96 := (fun (q11 : Reidx q1)
                                                                                                        (q12 : ∀ (i : ShelfModel.Sample), 0 < q5 (q11.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Band) q4 _ J _ (fun i => q2
                                                                                                        (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (Transfer.doneClose _ _ q20) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (HB.b J) _ (fun i => (q2
                                                                                                        (q11.run i)).b) (@Transfer.Prog.models_empty q11.stage) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 2 _ (fun i =>
                                                                                                        Nat.cast 2) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 2)) :);
                                                                                                        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q21 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                                        ℝ) q7 _ (HB.a J) _ (fun i => (q2 (q11.run i)).a) q25 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                                        (@instMulHy._proof_1 ℝ Real.instMul 2 (HB.a J)) _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q37 _ (fun i =>
                                                                                                        Nat.cast 2 * (q2 (q11.run i)).a) q23 q36 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :);
                                                                                                        have q95 := (fun (q40 : Reidx q11.stage) (q41 : ∀ (i : ShelfModel.Sample), (q2 (q11.run (q40.run i))).b ≤ Nat.cast 2 * (q2 (q11.run
                                                                                                        (q40.run i))).a) => have q85 := (fun (q84 : ShelfModel.Sample) => q12 (q40.run q84) :);
                                                                                                        have q86 := (@Transfer.Prog.models_assumeProof q40.stage ((_ : (_ : PUnit.{1}) × Band) × ℝ) (fun ρ => 0 < ρ.2) _ q72 ht (fun i =>
                                                                                                        ⟨⟨PUnit.unit, q2 (q11.run (q40.run i))⟩, q5 (q11.run (q40.run i))⟩) q85 (@Transfer.Prog.models_push _ _ _ q7 _ t _ _
                                                                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ J _
                                                                                                        (Rep.reidx q3 q11) q40)) (@Rep.reidx _ q7 _ t _ (@Rep.reidx q1 q7 _ t q5 q6 q11) q40)) :);
                                                                                                        have q87 := (@Transfer.Prog.models_assumeProof q40.stage ({ ρ : (_ : (_ : PUnit.{1}) × Band) × ℝ // OfNat.ofNat (nat_lit 0) < ρ.2 })
                                                                                                        (fun ρ => ρ.1.1.2.b ≤ Nat.cast 2 * ρ.1.1.2.a) (HB.b J ≤ q37) q74 h (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q40.run i))⟩, q5 (q11.run
                                                                                                        (q40.run i))⟩, q12 (q40.run i)⟩) q41 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q83) _ q87 :);
                                                                                                        have q89 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (mk J t ht h) _ (fun (i : ShelfModel.Sample) => @Stamp.mk (q2
                                                                                                        (q11.run (q40.run i))) (q5 (q11.run (q40.run i))) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) => @LE.le Real Real.instLE ρ.1.1.2.b (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
                                                                                                        (@Nat.cast Real Real.instNatCast (nat_lit 2)) ρ.1.1.2.a)) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) (fun (ρ : @Sigma PUnit.{1} fun
                                                                                                        (ρ : PUnit.{1}) => Band) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Band) PUnit.unit (q2 (@Reidx.run q1 q11 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i)))) (q5 (@Reidx.run q1 q11 (@Reidx.run (@Reidx.stage q1 q11) q40 i)))) (q12 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i))) (q41 i)).1.2) ((@Subtype.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) => @LE.le Real Real.instLE ρ.1.1.2.b (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
                                                                                                        (@Nat.cast Real Real.instNatCast (nat_lit 2)) ρ.1.1.2.a)) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) fun
                                                                                                        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) => Real) => @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0)
                                                                                                        (@Zero.toOfNat0 Real Real.instZero)) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Band) (fun (ρ : @Sigma PUnit.{1} fun
                                                                                                        (ρ : PUnit.{1}) => Band) => Real) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Band) PUnit.unit (q2 (@Reidx.run q1 q11 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i)))) (q5 (@Reidx.run q1 q11 (@Reidx.run (@Reidx.stage q1 q11) q40 i)))) (q12 (@Reidx.run
                                                                                                        (@Reidx.stage q1 q11) q40 i))) (q41 i)).2)) (@Transfer.Prog.models_empty q40.stage) q88 :);
                                                                                                        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q89 :); have q91 := (Transfer.tr_eq _ _ (Slot.t
                                                                                                        (mk J t ht h)) _ _ _ q90 (Rep.reidx (Rep.reidx q6 q11) q40) :); have q93 := (fun (q92 : ShelfModel.Sample) => q0 _ _ (q12 (q40.run q92))
                                                                                                        (q41 q92) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q91 q93) :) :); (Transfer.dischargeProof _ _ _ h _ q39 q95 :) :);
                                                                                                        (Transfer.dischargeProof _ _ _ ht _ q10 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q97 :) :);
                                                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Band) q99 :)
                                                                                                      exact Transfer.doneClose _ _ q101); clear J t ht h; intro J t ht h); rfl

theorem ext {s u : Slot} (h : s.I = u.I) (e : s.t = u.t) : s = u := by (suffices q0 : ∀ {s u : Stamp}, s.toBand = u.toBand → s.t = u.t → s = u from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Stamp) (q8 : Rep q6 s q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Stamp) (fixed Stamp) _ s _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q9
                                                                             (@Transfer.tr_std q6 Type Band) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stamp) q11 :)
                                                                           have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q16 u q17) => have q19 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Stamp) (fixed Stamp) _ u _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _
                                                                             (fixed Band) _ q19 (@Transfer.tr_std q16 Type Band) :); (Transfer.doneBase q16 _ q20 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stamp) q21 :)
                                                                           have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Stamp) (q30 : Rep q28 s q29) => have q31 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Stamp) (fixed Stamp) _ s _ q29 (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _
                                                                             (fixed ℝ) _ q31 (@Transfer.tr_std q28 Type ℝ) :); (Transfer.doneBase q28 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Stamp) q33 :)
                                                                           have q45 := fun (q38 : ShelfModel.Stage) => have q43 := (fun (q39 : ShelfModel.Sample → Stamp) (q40 : Rep q38 u q39) => have q41 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Stamp) (fixed Stamp) _ u _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _
                                                                             (fixed ℝ) _ q41 (@Transfer.tr_std q38 Type ℝ) :); (Transfer.doneBase q38 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Stamp) q43 :)
                                                                           have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                                                             have q58 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 u q4) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ u _ q4
                                                                             (@Transfer.Prog.models_empty q1) q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q56 := (fun (q26 : Reidx q1)
                                                                             (q27 : ∀ (i : ShelfModel.Sample), (q2 (q26.run i)).toBand = (q4 (q26.run i)).toBand) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                                             (fixed Stamp) _ s _ (fun i => q2 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q3 q26) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (Transfer.doneClose _ _ q35) _ q36 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ u _ (fun i => q4 (q26.run i))
                                                                             (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q5 q26) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q46 :);
                                                                             have q54 := (fun (q48 : Reidx q26.stage) (q49 : ∀ (i : ShelfModel.Sample), (q2 (q26.run (q48.run i))).t = (q4 (q26.run (q48.run i))).t) =>
                                                                             have q50 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q26) q48) (Rep.reidx (Rep.reidx q5 q26) q48) :); have q52 := (fun (q51 : ShelfModel.Sample) => q0
                                                                             (q27 (q48.run q51)) (q49 q51) :); (Transfer.doneBase q48.stage _ (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ (t s)
                                                                             (t u) _ _ q37 q47) q54 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_eq _ _ (I s) (I u) _ _ q15 q25) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                             (@Transfer.tr_std q1 Type Stamp) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q60 :)
                                                                           exact Transfer.doneClose _ _ q62); clear s u h e; intro s u h e); exact Stamp.ext (congrArg _ h) (congrArg _ h) e

theorem le_def (v : Slot) : s ≤ v ↔ s.I ⊆ v.I ∧ s.t ≤ v.t := by (suffices q0 : ∀ (s v : Stamp), s ≤ v ↔ s.toBand ⊆ v.toBand ∧ s.t ≤ v.t from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → Stamp) (q11 : Rep q9 s q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stamp) (fixed Stamp) _ s _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q12
                                                                      (@Transfer.tr_std q9 Type Band) :); (Transfer.doneBase q9 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stamp) q14 :)
                                                                    have q26 := fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → Stamp) (q21 : Rep q19 v q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stamp) (fixed Stamp) _ v _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q22
                                                                      (@Transfer.tr_std q19 Type Band) :); (Transfer.doneBase q19 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Stamp) q24 :)
                                                                    have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → Stamp) (q33 : Rep q31 s q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stamp) (fixed Stamp) _ s _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _ (fixed ℝ) _ q34
                                                                      (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stamp) q36 :)
                                                                    have q48 := fun (q41 : ShelfModel.Stage) => have q46 := (fun (q42 : ShelfModel.Sample → Stamp) (q43 : Rep q41 v q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Stamp) (fixed Stamp) _ v _ q42 (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _ (fixed ℝ) _ q44
                                                                      (@Transfer.tr_std q41 Type ℝ) :); (Transfer.doneBase q41 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Stamp) q46 :)
                                                                    have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                                      (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q16) _ q6 :);
                                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q17 :);
                                                                      have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q6 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (t s) _ (fun i =>
                                                                      (q2 i).t) (@Transfer.Prog.models_empty q1) q39 :); have q56 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 v q4) => have q7 := (Transfer.Prog.models_push _
                                                                      (fun ρ => Stamp) (fixed Stamp) _ v _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q27 := (Transfer.Prog.models_push _
                                                                      (fun ρ => Stamp) (fixed Stamp) _ v _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :);
                                                                      have q29 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I v) _ (fun i => (q4 i).toBand) q18 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                      ρ.1.2 ⊆ ρ.2) _ _ q29 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q27 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                      (fixed ℝ) _ (t v) _ (fun i => (q4 i).t) q40 q49 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q52 := (Transfer.tr_iff _ _ _ _ q8
                                                                      (Transfer.tr_and _ _ _ _ q30 q51) :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 (q2 q53) (q4 q53) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q52 q54) :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q58 :)
                                                                    exact Transfer.doneClose _ _ q60); clear s le_def v; intro s v); rfl

theorem t_pos : 0 < s.t := by (suffices q0 : ∀ (s : Stamp), 0 < s.t from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q5 s q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q6
                                    (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stamp) q10 :)
                                  have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
                                    (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                    have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (t s) _ (fun i => (q2 i).t) q4 q14 :);
                                    have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q19 :)
                                  exact Transfer.doneClose _ _ q21); clear s t_pos; intro s); exact s.t_pos
theorem a_pos : 0 < s.a := s.I.a_pos
theorem b_pos : 0 < s.b := s.I.b_pos
theorem lt : s.a < s.b := s.I.lt
theorem ell_pos : 0 < s.ell := s.I.ell_pos
theorem b_le : s.b ≤ 2*s.a := by (suffices q0 : ∀ (s : Stamp), s.b ≤ Nat.cast (nat_lit 2) * s.a from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Band) (q6 : Rep q4 (I s) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ q5
                                       (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Band) q9 :)
                                     have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Stamp) (q14 : Rep q12 s q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q13
                                       (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q15 (@Transfer.tr_std q12 Type Band) :);
                                       (Transfer.doneBase q12 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stamp) q17 :)
                                     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q34 := fun (q27 : ShelfModel.Stage) => have q32 := (fun (q28 : ShelfModel.Sample → Band) (q29 : Rep q27 (I s) q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
                                       (I s) _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ (fixed ℝ) _ q30 (@Transfer.tr_std q27 Type ℝ) :);
                                       (Transfer.doneBase q27 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type Band) q32 :)
                                     have q44 := fun (q1 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ
                                       (Nat.cast 2)) :); have q42 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
                                       (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q22 :); have q24 := (Transfer.Prog.models_push _
                                       (fun ρ => ℝ) (fixed ℝ) _ (b s) _ (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q23 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q22 :);
                                       have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (a s) _ (fun i => (q2 i).a) q26 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2
                                       (a s)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 * a s) _ (fun i => Nat.cast 2 * (q2 i).a) q24 q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 ≤ ρ.2) _ _ q38 :); have q41 := (Transfer.finish _ _ q39 (fun (q40 : ShelfModel.Sample) => q0 (q2 q40)) :); (Transfer.doneBase q1 _ q41 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q42 :)
                                     exact Transfer.doneClose _ _ q44); clear s b_le; intro s); exact s.b_le

private theorem b_le' : s.I.b ≤ 2*s.I.a := s.b_le

theorem ell_lt : s.I.ell < 1 := by
  (suffices q0 : ∀ (s : Stamp), Band.ell s.toBand < 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Band) (q6 : Rep q4 (I s) q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Band) q9 :)
      have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Stamp) (q14 : Rep q12 s q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q15 (@Transfer.tr_std q12 Type Band) :); (Transfer.doneBase q12 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stamp) q17 :)
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand)
        (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HB.ell (I s)) _ (fun i => Band.ell
        (q2 i).toBand) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q1 ℝ 1) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q25 :); have q28 := (Transfer.finish _ _ q26 (fun (q27 : ShelfModel.Sample) => q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q29 :)
      exact Transfer.doneClose _ _ q31); clear s ell_lt; intro s)
  apply (Real.log_le_log (div_pos s.pos' s.pos)
    ((div_le_iff₀ s.pos).2 s.b_le)).trans_lt
  exact (Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)).trans_le (by norm_num)
theorem mu_pos : 0 < s.mu := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 let q4 := Tropic.Step.zero q3
                                 let q5 := t s * ell s
                                 have q9 := fun (q7 : Tropic.Good q3 false false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q3 true true (t s)) (Tropic.Op.ltNot q3 q4 (t s)) (t_pos s) (Tropic.Step.of_zero q3 (t s) true q7)
                                 let q11 := HB.ell (I s)
                                 have q13 := fun (q10 : Tropic.Good q3 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q3 true true q11) (Tropic.Op.ltNot q3 q4 q11) (HB.ell_pos (I s)) (Tropic.Step.of_zero q3 q11 true q10)
                                 have q16 := fun (q14 : ¬Tropic.Good q3 true false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q3 true true (t s)) (Tropic.Op.ltNot q3 q4 (t s)) (t_pos s) (Tropic.Step.sign_cover _ _ q14)
                                 have q19 := fun (q17 : ¬Tropic.Good q3 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q3 true true q11) (Tropic.Op.ltNot q3 q4 q11) (HB.ell_pos (I s)) (Tropic.Step.sign_cover _ _ q17)
                                 have q20 := Tropic.Step.prod_sign q3 (t s) q11 q5 rfl false false (Classical.byContradiction q16) (Classical.byContradiction q19)
                                 have q22 := fun (q6 : Tropic.Good q3 true true q5) => Tropic.Step.prod_nz q3 (t s) q11 q5 rfl q9 q13 (Tropic.Step.sign_zero _ _ q20 q6)
                                 have q23 := @Iff.mpr (0 < mu s) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) q22
                                 exact Classical.byContradiction (fun (q1 : ¬0 < mu s) => q1 q23))

theorem nu_pos : 0 < s.nu := by
  unfold nu
  exact mul_pos s.t_pos (sub_pos.mpr ((inv_lt_inv₀ s.b_pos s.a_pos).mpr s.lt))

theorem nu_bounds : s.mu / s.b ≤ s.nu ∧ s.nu ≤ s.mu / s.a := by
  simp only [mu,nu,mul_div_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    (suffices q0 : ∀ (x2 : Stamp), @LE.le ℝ Real.instPreorder.toLE (Band.ell x2.toBand / x2.b) (x2.a⁻¹ - x2.b⁻¹) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (ell s) (b s)
        let q8 := fixed Band
        let q10 := fixed ℝ
        have q14 := fun (q5 : ShelfModel.Stage) => have q12 := (fun (q6 : ShelfModel.Sample → Band) (q7 : Rep q5 (I s) q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Band) q8 _ (I s) _ q6 (@Transfer.Prog.models_empty q5) q7 :);
          have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ q10 _ q9 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Band) q12 :)
        have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Stamp) (q17 : Rep q15 s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q16
          (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ q8 _ q18 (@Transfer.tr_std q15 Type Band) :); (Transfer.doneBase q15 _ q19 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stamp) q20 :)
        have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Band) (q30 : Rep q28 (I s) q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Band) q8 _ (I s) _ q29
          (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q10 _ q31 (@Transfer.tr_std q28 Type ℝ) :); (Transfer.doneBase q28 _ q32 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Band) q33 :)
        have q39 := @instSubHy._proof_1 ℝ Real.instSub ((a s)⁻¹) ((b s)⁻¹)
        have q47 := fun (q40 : ShelfModel.Stage) => have q45 := (fun (q41 : ShelfModel.Sample → Band) (q42 : Rep q40 (I s) q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Band) q8 _ (I s) _ q41
          (@Transfer.Prog.models_empty q40) q42 :); have q44 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q10 _ q43 (@Transfer.tr_std q40 Type ℝ) :); (Transfer.doneBase q40 _ q44 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type Band) q45 :)
        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Band) q8 _ (I s) _ (fun i => (q2 i).toBand)
          (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ell s) _ (fun i => Band.ell (q2 i).toBand)
          (@Transfer.Prog.models_empty q1) q26 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q25 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (b s) _ (fun i => (q2 i).b) q27 q36 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ell s / b s) _ (fun i => Band.ell (q2 i).toBand / (q2 i).b) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q37) :);
          have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q25 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (a s) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q48 :);
          have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (a s)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ ((a s)⁻¹) _ (fun i => (q2 i).a⁻¹)
          (@Transfer.Prog.models_empty q1) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (b s) _ (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q36 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv (b s)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ ((b s)⁻¹) _ (fun i => (q2 i).b⁻¹) q51 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
          ((a s)⁻¹ - (b s)⁻¹) _ (fun i => (q2 i).a⁻¹ - (q2 i).b⁻¹) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q54) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q58 := (Transfer.finish _ _ q56 (fun
          (q57 : ShelfModel.Sample) => q0 (q2 q57)) :); (Transfer.doneBase q1 _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q59 :)
        exact Transfer.doneClose _ _ q61); clear s nu_bounds; intro s)
    apply (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos))
      s.pos'.le).trans_eq
    field_simp [s.pos'.ne',s.pos.ne']
  · apply mul_le_mul_of_nonneg_left _ s.t_pos.le
    (suffices q0 : ∀ (x2 : Stamp), @LE.le ℝ Real.instPreorder.toLE (x2.a⁻¹ - x2.b⁻¹) (Band.ell x2.toBand / x2.a) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q5 := @instSubHy._proof_1 ℝ Real.instSub ((a s)⁻¹) ((b s)⁻¹)
        let q9 := fixed Band
        have q14 := fun (q6 : ShelfModel.Stage) => have q12 := (fun (q7 : ShelfModel.Sample → Band) (q8 : Rep q6 (I s) q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Band) q9 _ (I s) _ q7 (@Transfer.Prog.models_empty q6) q8 :);
          have q11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.a) _ q4 _ q10 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Band) q12 :)
        have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Stamp) (q17 : Rep q15 s q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q16
          (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ q9 _ q18 (@Transfer.tr_std q15 Type Band) :); (Transfer.doneBase q15 _ q19 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stamp) q20 :)
        have q37 := fun (q30 : ShelfModel.Stage) => have q35 := (fun (q31 : ShelfModel.Sample → Band) (q32 : Rep q30 (I s) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Band) q9 _ (I s) _ q31
          (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.b) _ q4 _ q33 (@Transfer.tr_std q30 Type ℝ) :); (Transfer.doneBase q30 _ q34 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type Band) q35 :)
        have q43 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (ell s) (a s)
        have q51 := fun (q44 : ShelfModel.Stage) => have q49 := (fun (q45 : ShelfModel.Sample → Band) (q46 : Rep q44 (I s) q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Band) q9 _ (I s) _ q45
          (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ q4 _ q47 (@Transfer.tr_std q44 Type ℝ) :); (Transfer.doneBase q44 _ q48 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Band) q49 :)
        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Band) q9 _ (I s) _ (fun i => (q2 i).toBand)
          (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a s) _ (fun i => (q2 i).a)
          (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (a s)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((a s)⁻¹) _ (fun i =>
          (q2 i).a⁻¹) (@Transfer.Prog.models_empty q1) q28 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q25 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (b s) _ (fun i => (q2 i).b)
          (@Transfer.Prog.models_empty q1) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (b s)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((b s)⁻¹) _ (fun i =>
          (q2 i).b⁻¹) q29 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((a s)⁻¹ - (b s)⁻¹) _ (fun i => (q2 i).a⁻¹ - (q2 i).b⁻¹) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q41) :);
          have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q25 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ell s) _ (fun i => Band.ell (q2 i).toBand) (@Transfer.Prog.models_empty q1) q52 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (a s) _ (fun i => (q2 i).a) q53 q26 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ell s / a s) _ (fun i => Band.ell (q2 i).toBand / (q2 i).a) q42
          (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q54) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q58 := (Transfer.finish _ _ q56 (fun (q57 : ShelfModel.Sample) => q0 (q2 q57)) :);
          (Transfer.doneBase q1 _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q59 :)
        exact Transfer.doneClose _ _ q61); clear s nu_bounds; intro s)
    apply le_trans _ (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos))
      s.pos.le)
    apply le_of_eq
    field_simp [s.pos'.ne',s.pos.ne']

theorem self_bounds :
    s.t * s.nu / 2 ≤ s.self ∧ s.self ≤ s.t * (s.t * 2 / s.a) := by
  have h : 2 < 2/s.ell := (lt_div_iff₀ s.ell_pos).2 (by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q3 := 2 * ell s
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         have q6 := Tropic.Op.scaleMul q5 2 (HB.ell (I s)) q3 1 2 rfl (Tropic.Op.castRow q5 2)
                                                         let q7 := Tropic.Step.one q5
                                                         let q8 := Tropic.Op.sub q5 2 q3
                                                         let q9 := Tropic.Op.sub q5 q7 (HB.ell (I s))
                                                         let q10 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => 2) (Tropic.fork q5 1 (fun h => q7) fun h => q3)) (Tropic.fork q5 3 (fun h => HB.ell
                                                           (I s)) (Tropic.fork q5 4 (fun h => q8) fun h => q9)) }
                                                         have q11 := Tropic.spot_intro q5 q10 3 (HB.ell (I s)) 19 rfl rfl
                                                         have q12 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q10 2 q3 19 rfl rfl) _ _ q11 _ _ q6
                                                         have q13 := Tropic.Lin.rscale q5 q10 2 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q10 0 2 19 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 19 1))
                                                           (Tropic.spot_intro q5 q10 1 q7 19 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)
                                                         have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 4 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q10 0 2 19 rfl rfl)
                                                           (Tropic.Op.subRow q5 2 q3)
                                                         have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q9 _ (@Tropic.spot_intro q5 q10 5 q9 19 rfl rfl) _ _ q11 q7 _
                                                           (Tropic.spot_intro q5 q10 1 q7 19 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) 2
                                                         have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                                         have q25 := fun (q23 : Tropic.Good q5 true true q9) => @Iff.mp (HB.ell (I s) < 1) _ (Tropic.Op.ltNot q5 (HB.ell (I s)) q7) (ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q7 _) q23)
                                                         have q27 := fun (q1 : ¬q3 < 2) => have q19 := (fun (q18 : ¬Tropic.Op.le q5 2 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q3 _) q18) :); have q20 := (@Iff.mp _
                                                           (Tropic.Good q5 true true q8) (Tropic.Op.leSub q5 2 q3) (Classical.byContradiction q19) :); have q21 := (Tropic.Lin.ofGood q5 q10 true q9 true q8 (Tropic.Pack.spot (Nat.pow 19 4))
                                                           (Tropic.spot_intro q5 q10 4 q8 19 rfl rfl) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 19 4))) q21 :); (Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                       (Nat.pow 19 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 19 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                                                       (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 2))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 19 4)))) q22 1 (@Tropic.checked q5 q10 _ 19 rfl rfl) q25 :)
                                                         exact Classical.byContradiction q27))
  unfold self
  constructor
  · have g : 1/2 ≤ hlog (2/s.ell) := by
      (suffices q0 : ∀ (s : Stamp), Nat.cast (nat_lit 2) < Nat.cast (nat_lit 2) / Band.ell s.toBand → OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) ≤ Real.log (Nat.cast (nat_lit 2) / Band.ell s.toBand) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed ℝ
          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q7 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 (ell s)
          have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Band) (q10 : Rep q8 (I s) q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ q9
            (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ q4 _ q11 (@Transfer.tr_std q8 Type ℝ) :); (Transfer.doneBase q8 _ q12 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Band) q13 :)
          have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q16 s q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q17
            (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q19 (@Transfer.tr_std q16 Type Band) :); (Transfer.doneBase q16 _ q20 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stamp) q21 :)
          let q29 := 2 / ell s
          have q34 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
          have q50 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q48 := (fun
            (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q25 :);
            have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ell s) _ (fun i => Band.ell (q2 i).toBand) q6 q27 :);
            have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast 2 / Band.ell (q2 i).toBand) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q28) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q30 :); have q47 := (fun (q32 : Reidx q1) (q33 : ∀ (i : ShelfModel.Sample), Nat.cast 2 < Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _
            (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _)) :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (1 / 2) _ (fun i => 1 / Nat.cast 2) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2)
            (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage ℝ (Nat.cast 2)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 (q32.run i)).toBand)
            (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q32.stage)
            (@Rep.reidx q1 _ _ s q2 q3 q32))) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ell s) _ (fun i => Band.ell (q2
            (q32.run i)).toBand) q37 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand) (@Transfer.Prog.models_empty q32.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q40) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q29) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog q29) _ (fun i => Real.log
            (Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand)) q36 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q46 := (Transfer.finish _ _ q44 (fun (q45 : ShelfModel.Sample) => q0 _ (q33 q45)) :);
            (Transfer.doneBase q32.stage _ q46 :) :); (Transfer.dischargeProof _ _ _ h _ q31 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q48 :)
          exact Transfer.doneClose _ _ q50); clear s self_bounds h; intro s h)
      apply le_trans _ (Real.log_le_log (by norm_num) h.le)
      norm_num [one_div]
      simpa [show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left g (by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := HB.b (I s)
                                           let q6 := Tropic.Step.zero q3
                                           have q8 := fun (q5 : ¬Tropic.Good q3 true false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q3 true true (t s)) (Tropic.Op.ltNot q3 q6 (t s)) (t_pos s) (Tropic.Step.sign_cover _ _ q5)
                                           let q9 := HB.ell (I s)
                                           let q10 := Tropic.Op.inv q3 q9
                                           have q13 := fun (q11 : ¬Tropic.Good q3 true false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q3 true true q9) (Tropic.Op.ltNot q3 q6 q9) (HB.ell_pos (I s)) (@Iff.mp _ _
                                             (@Tropic.Step.inv_good q3 q9 q10 rfl _ _) (@Tropic.Step.sign_cover q3 q10 q11))
                                           have q14 := Iff.mp (Tropic.Step.inv_good q3 q9 q10 rfl true false) (Classical.byContradiction q13)
                                           have q15 := Tropic.Step.prod_sign q3 (t s) q9 (t s * ell s) rfl false false (Classical.byContradiction q8) q14
                                           let q17 := Tropic.Op.inv q3 q4
                                           let q19 := HB.a (I s)
                                           let q20 := mu s / b s
                                           let q21 := Tropic.Op.sub q3 q20 (nu s)
                                           let q22 := Tropic.Op.sub q3 q4 q19
                                           let q23 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q21) (Tropic.fork q3 1 (fun h => nu s) fun h => q20)) (Tropic.fork q3 3 (fun h => q22)
                                             (Tropic.fork q3 4 (fun h => q19) fun h => q4)) }
                                           have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q23 3 q22 7 rfl rfl) _ _ (Tropic.spot_intro q3 q23 4 q19 7 rfl rfl) _ _ (Tropic.spot_intro q3 q23 5 q4 7 rfl rfl)
                                             (Tropic.Op.subRow q3 q4 q19)
                                           have q25 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                           have q29 := fun (q27 : ¬Tropic.Good q3 true false q22) => Iff.mp (Tropic.Op.ltNot q3 q19 q4) (HB.lt (I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 q19) (@Tropic.Step.sign_cover q3 q22 q27))
                                           have q30 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q3 q23 3 q22 7 rfl rfl) (Classical.byContradiction q29)
                                           have q33 := fun (q18 : ¬Tropic.Promo q3 true q19 q4) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q23 5 q4 7 rfl rfl) q18 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) q26 (Tropic.Pack.spot (Nat.pow 7 3)) q30 :);
                                             (Tropic.Lin.finish q3 q23 true q19 true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q3 _ 4 q19 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))
                                                (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q31) 0 (@Tropic.checked q3 q23 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 q6 q19) (@HB.a_pos _)) :)
                                           have q35 := fun (q16 : ¬Tropic.Good q3 true false q17) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q33) (@Iff.mp _ _ (@Tropic.Step.inv_good q3 q4 q17 rfl _ _)
                                             (@Tropic.Step.sign_cover q3 q17 q16))
                                           have q36 := Tropic.Step.prod_sign q3 (t s * ell s) q17 q20 (Tropic.Op.divRow q3 (t s * ell s) q4) false false q15 (Classical.byContradiction q35)
                                           have q37 := Tropic.Lin.ofGood _ _ _ (nu s) false _ _ (Tropic.spot_intro q3 q23 2 q20 7 rfl rfl) q36
                                           have q38 := @Iff.mp _ (Tropic.Good q3 true true q21) (Tropic.Op.leSub q3 q20 (nu s)) (And.left (nu_bounds s))
                                           have q39 := Tropic.Lin.ofGood _ _ _ (nu s) _ _ _ (Tropic.spot_intro q3 q23 0 q21 7 rfl rfl) q38
                                           have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q39
                                           have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q23 0 q21 7 rfl rfl) _ _ (Tropic.spot_intro q3 q23 1 (nu s) 7 rfl rfl) _ _ (Tropic.spot_intro q3 q23 2 q20 7 rfl rfl)
                                             (Tropic.Op.subRow q3 q20 (nu s))
                                           have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (nu s) _ q41) _ q40
                                           have q47 := fun (q1 : ¬0 ≤ t s * nu s) => have q45 := (fun (q43 : Tropic.Good q3 true false (nu s)) => have q44 := (Tropic.Step.prod_sign q3 (t s) (nu s) (t s * nu s) rfl false false
                                             (Classical.byContradiction q8) q43 :); (q1 q44 :) :); (Tropic.Lin.finish q3 q23 true (nu s) false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q42 0
                                                                                                      (@Tropic.checked q3 q23 _ 7 rfl rfl) q45 :)
                                           exact Classical.byContradiction q47))
  · apply calc
      _ ≤ s.t * s.nu * (2/s.ell) := mul_le_mul_of_nonneg_left ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                      let q4 := HB.b (I s)
                                                                      let q6 := Tropic.Step.zero q3
                                                                      have q8 := fun (q5 : ¬Tropic.Good q3 true false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q3 true true (t s)) (Tropic.Op.ltNot q3 q6 (t s)) (t_pos s)
                                                                        (Tropic.Step.sign_cover _ _ q5)
                                                                      let q9 := HB.ell (I s)
                                                                      let q10 := Tropic.Op.inv q3 q9
                                                                      have q13 := fun (q11 : ¬Tropic.Good q3 true false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q3 true true q9) (Tropic.Op.ltNot q3 q6 q9) (HB.ell_pos (I s)) (@Iff.mp _ _
                                                                        (@Tropic.Step.inv_good q3 q9 q10 rfl _ _) (@Tropic.Step.sign_cover q3 q10 q11))
                                                                      have q14 := Iff.mp (Tropic.Step.inv_good q3 q9 q10 rfl true false) (Classical.byContradiction q13)
                                                                      have q15 := Tropic.Step.prod_sign q3 (t s) q9 (t s * ell s) rfl false false (Classical.byContradiction q8) q14
                                                                      let q17 := Tropic.Op.inv q3 q4
                                                                      let q19 := HB.a (I s)
                                                                      let q20 := mu s / b s
                                                                      let q21 := Tropic.Op.sub q3 q20 (nu s)
                                                                      let q22 := Tropic.Op.sub q3 q4 q19
                                                                      let q23 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q21) (Tropic.fork q3 1 (fun h => nu s) fun h => q20)) (Tropic.fork q3 3
                                                                        (fun h => q22) (Tropic.fork q3 4 (fun h => q19) fun h => q4)) }
                                                                      have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q23 3 q22 7 rfl rfl) _ _ (Tropic.spot_intro q3 q23 4 q19 7 rfl rfl) _ _
                                                                        (Tropic.spot_intro q3 q23 5 q4 7 rfl rfl) (Tropic.Op.subRow q3 q4 q19)
                                                                      have q25 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                                                      have q29 := fun (q27 : ¬Tropic.Good q3 true false q22) => Iff.mp (Tropic.Op.ltNot q3 q19 q4) (HB.lt (I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 q19)
                                                                        (@Tropic.Step.sign_cover q3 q22 q27))
                                                                      have q30 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q3 q23 3 q22 7 rfl rfl) (Classical.byContradiction q29)
                                                                      have q33 := fun (q18 : ¬Tropic.Promo q3 true q19 q4) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q23 5 q4 7 rfl rfl) q18 :);
                                                                        have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) q26 (Tropic.Pack.spot (Nat.pow 7 3)) q30 :);
                                                                        (Tropic.Lin.finish q3 q23 true q19 true (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro q3 _ 4 q19 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q31) 0 (@Tropic.checked q3 q23 _ 7 rfl rfl)
                                                                           (@Iff.mp _ _ (@Tropic.Op.ltNot q3 q6 q19) (@HB.a_pos _)) :)
                                                                      have q35 := fun (q16 : ¬Tropic.Good q3 true false q17) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q33) (@Iff.mp _ _
                                                                        (@Tropic.Step.inv_good q3 q4 q17 rfl _ _) (@Tropic.Step.sign_cover q3 q17 q16))
                                                                      have q36 := Tropic.Step.prod_sign q3 (t s * ell s) q17 q20 (Tropic.Op.divRow q3 (t s * ell s) q4) false false q15 (Classical.byContradiction q35)
                                                                      have q37 := Tropic.Lin.ofGood _ _ _ (nu s) false _ _ (Tropic.spot_intro q3 q23 2 q20 7 rfl rfl) q36
                                                                      have q38 := @Iff.mp _ (Tropic.Good q3 true true q21) (Tropic.Op.leSub q3 q20 (nu s)) (And.left (nu_bounds s))
                                                                      have q39 := Tropic.Lin.ofGood _ _ _ (nu s) _ _ _ (Tropic.spot_intro q3 q23 0 q21 7 rfl rfl) q38
                                                                      have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q39
                                                                      have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q23 0 q21 7 rfl rfl) _ _ (Tropic.spot_intro q3 q23 1 (nu s) 7 rfl rfl) _ _
                                                                        (Tropic.spot_intro q3 q23 2 q20 7 rfl rfl) (Tropic.Op.subRow q3 q20 (nu s))
                                                                      have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (nu s) _ q41) _ q40
                                                                      have q47 := fun (q1 : ¬0 ≤ t s * nu s) => have q45 := (fun (q43 : Tropic.Good q3 true false (nu s)) => have q44 := (Tropic.Step.prod_sign q3 (t s) (nu s)
                                                                        (t s * nu s) rfl false false (Classical.byContradiction q8) q43 :); (q1 q44 :) :);
                                                                        (Tropic.Lin.finish q3 q23 true (nu s) false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q42 0 (@Tropic.checked q3 q23 _ 7 rfl rfl) q45 :)
                                                                      exact Classical.byContradiction q47))
      _ ≤ s.t * (s.mu / s.a) * (2/s.ell) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.nu_bounds.2 (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                 have q6 := fun (q2 : ¬Tropic.Good q4 true false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q4 true true (t s)) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (t s))
                                                                                   (t_pos s) (Tropic.Step.sign_cover _ _ q2)
                                                                                 have q7 := fun (q1 : ¬0 ≤ t s) => q1 (Classical.byContradiction q6)
                                                                                 exact Classical.byContradiction q7))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                            let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                            let q5 := Tropic.Op.inv q4 (HB.ell (I s))
                                                                                                                            have q6 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q4 2 (HB.ell (I s))) (Tropic.Op.castRow q4 2)
                                                                                                                            have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 / ell s) fun h => q5 }) 0
                                                                                                                              (2 / ell s) 7 rfl rfl
                                                                                                                            have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 / ell s) fun h => q5 }) 1 q5 7 rfl rfl
                                                                                                                            have q9 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q6)
                                                                                                                            have q13 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (HB.ell (I s))
                                                                                                                            have q15 := fun (q12 : Tropic.Good q4 true true q5) => @Iff.mp (0 < HB.ell (I s)) (¬Tropic.Good q4 true true (HB.ell
                                                                                                                              (I s))) q13 (HB.ell_pos (I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q5 rfl _ _) q12)
                                                                                                                            have q17 := fun (q1 : ¬0 ≤ 2 / ell s) => have q10 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q7
                                                                                                                              (Tropic.Step.sign_cover q4 (2 / ell s) q1) :); have q11 := (Tropic.Lin.plus _ _ _ _ _ q9 (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.spot (Nat.pow 7 0))) q10 :);
                                                                                                                              (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => 2 / ell s) fun h => q5 }) true q5 true
                                                                                                                                 (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                 (Nat.pow 7 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) q11 1
                                                                                                                                 (@Tropic.checked q4 _ _ 7 rfl rfl) q15 :)
                                                                                                                            exact Classical.byContradiction q17))
      _ = _ := ?_
    · (suffices q0 : ∀ (x3 : Stamp), (Nat.cast (nat_lit 2) < Nat.cast (nat_lit 2) / Band.ell x3.toBand) → @LE.le ℝ Real.instPreorder.toLE (Real.log (Nat.cast (nat_lit 2) / Band.ell x3.toBand)) (Nat.cast
         (nat_lit 2) / Band.ell x3.toBand) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed ℝ
          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q7 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 (ell s)
          have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → Band) (q10 : Rep q8 (I s) q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ q9
            (@Transfer.Prog.models_empty q8) q10 :); have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) _ q4 _ q11 (@Transfer.tr_std q8 Type ℝ) :); (Transfer.doneBase q8 _ q12 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Band) q13 :)
          have q23 := fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q16 s q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q17
            (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Band) (fun ρ => ρ.2.toBand) _ (fixed Band) _ q19 (@Transfer.tr_std q16 Type Band) :); (Transfer.doneBase q16 _ q20 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stamp) q21 :)
          let q29 := 2 / ell s
          have q48 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q46 := (fun
            (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q25 :);
            have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ell s) _ (fun i => Band.ell (q2 i).toBand) q6 q27 :);
            have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast 2 / Band.ell (q2 i).toBand) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q28) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q30 :); have q45 := (fun (q32 : Reidx q1) (q33 : ∀ (i : ShelfModel.Sample), Nat.cast 2 < Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i =>
            Nat.cast 2) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage ℝ (Nat.cast 2)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (I s) _ (fun i => (q2 (q32.run i)).toBand)
            (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q32.stage)
            (@Rep.reidx q1 _ _ s q2 q3 q32))) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ell s) _ (fun i => Band.ell (q2
            (q32.run i)).toBand) q34 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand) (@Transfer.Prog.models_empty q32.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q37) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q29) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog q29) _ (fun i => Real.log
            (Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand)) (@Transfer.Prog.models_empty q32.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _ (fun i => Nat.cast 2 / Band.ell (q2 (q32.run i)).toBand) q40
            (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q37) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); have q44 := (Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0 _ (q33 q43)) :);
            (Transfer.doneBase q32.stage _ q44 :) :); (Transfer.dischargeProof _ _ _ h _ q31 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q46 :)
          exact Transfer.doneClose _ _ q48); clear s self_bounds h; intro s h); exact Real.log_le_self (by linarith)
    · unfold mu; field_simp [s.ell_pos.ne']

theorem self_pos : 0 < s.self := by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := mu s / b s
                                     let q6 := Tropic.Op.sub q4 q5 (nu s)
                                     let q7 := HB.a (I s)
                                     let q8 := t s * nu s
                                     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q10 := q8 / 2
                                     let q11 := Tropic.Op.sub q4 q10 (self s)
                                     let q12 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => nu s) (Tropic.fork q4 2 (fun h => q5) (Tropic.fork q4 3 (fun h =>
                                                                        Tropic.Op.sub q4 (HB.b (I s)) q7) fun h => q7))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => HB.b (I s)) fun h => q10) (Tropic.fork q4 7 (fun h => q8)
                                       (Tropic.fork q4 8 (fun h => q11) fun h => self s))) }
                                     have q13 := @Iff.mp _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 q5 (nu s)) (And.left (nu_bounds s))
                                     have q14 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q12 0 q6 15 rfl rfl) q13
                                     let q19 := t s * ell s
                                     let q21 := Tropic.Step.zero q4
                                     have q23 := fun (q20 : Tropic.Good q4 false false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q4 true true (t s)) (Tropic.Op.ltNot q4 q21 (t s)) (t_pos s) (Tropic.Step.of_zero q4 (t s) true q20)
                                     let q25 := HB.ell (I s)
                                     have q27 := fun (q24 : Tropic.Good q4 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q4 true true q25) (Tropic.Op.ltNot q4 q21 q25) (HB.ell_pos (I s)) (Tropic.Step.of_zero q4 q25 true q24)
                                     let q29 := Tropic.Op.inv q4 (HB.b (I s))
                                     have q31 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 3 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q12 4 q7 15 rfl rfl) _ _
                                       (@Tropic.spot_intro q4 q12 5 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                     have q32 := Tropic.spot_intro q4 q12 5 (HB.b (I s)) 15 rfl rfl
                                     have q35 := fun (q33 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (I s)) q7)) => Iff.mp (Tropic.Op.ltNot q4 q7 (HB.b (I s))) (HB.lt (I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q7)
                                       (@Tropic.Step.sign_cover q4 _ q33))
                                     have q36 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q12 3 _ 15 rfl rfl) (Classical.byContradiction q35)
                                     have q39 := fun (q30 : ¬Tropic.Promo q4 true q7 (HB.b (I s))) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q30)
                                       (Tropic.Pack.spot (Nat.pow 15 3)) q36 :); (Tropic.Lin.finish q4 q12 true q7 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q12 4 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 3))))
                                                                                    (Tropic.Lin.plus _ _ _ _ _ q31 _ q37) 0 (@Tropic.checked q4 q12 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q21 q7) (@HB.a_pos _)) :)
                                     have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                     let q42 := Tropic.Op.inv q4 q7
                                     have q46 := fun (q41 : Tropic.Good q4 false false q7) => have q43 := (Iff.mpr (Tropic.Step.inv_good q4 q7 q42 rfl false false) q41 :); have q44 := (Iff.mp (Tropic.Step.inv_good q4 q7 q42 rfl true true)
                                       (Tropic.Step.of_zero _ _ true q43) :); (@Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 q21 q7) (HB.a_pos (I s)) q44 :)
                                     let q47 := Tropic.Step.two q4
                                     have q49 := fun (q28 : Tropic.Good q4 false false q29) => Tropic.Step.cmp_link _ q47 _ _ q40 q46 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q29 rfl _ _) q28)
                                     have q52 := fun (q50 : ¬Tropic.Good q4 true false (t s)) => @Iff.mp (0 < t s) (¬Tropic.Good q4 true true (t s)) (Tropic.Op.ltNot q4 q21 (t s)) (t_pos s) (Tropic.Step.sign_cover _ _ q50)
                                     have q55 := fun (q53 : ¬Tropic.Good q4 true false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q4 true true q25) (Tropic.Op.ltNot q4 q21 q25) (HB.ell_pos (I s)) (Tropic.Step.sign_cover _ _ q53)
                                     have q56 := Tropic.Step.prod_sign q4 (t s) q25 q19 rfl false false (Classical.byContradiction q52) (Classical.byContradiction q55)
                                     have q59 := fun (q57 : ¬Tropic.Good q4 true false q29) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ q29 rfl _ _)
                                       (@Tropic.Step.sign_cover q4 q29 q57))
                                     have q60 := Tropic.Step.prod_sign q4 q19 q29 q5 (Tropic.Op.divRow q4 q19 (HB.b (I s))) false false q56 (Classical.byContradiction q59)
                                     have q62 := fun (q18 : Tropic.Good q4 true true q5) => Tropic.Step.prod_nz _ q19 _ q5 (Tropic.Op.divRow q4 q19 (HB.b (I s))) (Tropic.Step.prod_nz q4 (t s) q25 q19 rfl q23 q27) q49
                                       (Tropic.Step.sign_zero _ _ q60 q18)
                                     have q64 := fun (q2 : ¬Tropic.Promo q4 true q5 (nu s)) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 (nu s) 15 rfl rfl) q2 :); have q16 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q14 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _
                                       (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q16 :);
                                       (Tropic.Lin.finish q4 q12 true q5 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q4 _ 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 15 0))))) q17 0 (@Tropic.checked q4 q12 _ 15 rfl rfl) q62 :)
                                     have q66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                                     have q67 := Tropic.Step.prod_nz _ q19 _ q5 (Tropic.Op.divRow q4 q19 (HB.b (I s))) (Tropic.Step.prod_nz q4 (t s) q25 q19 rfl q23 q27) q49
                                     have q70 := Tropic.Op.flipMul q4 q8 (Tropic.Op.inv q4 2) q10 (Tropic.Op.divRow q4 q8 2)
                                     have q71 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                     have q72 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q12 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q12 7 q8 15 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q70 q71)
                                     have q73 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzTimes q4 q12 _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 8 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 15 rfl rfl) q10 _
                                       (Tropic.spot_intro q4 q12 6 q10 15 rfl rfl) (@Tropic.Op.subRow q4 q10 _)) 2)
                                     have q79 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q10 (self s)) (@And.left _ _ (@self_bounds s))
                                     have q80 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q12 8 q11 15 rfl rfl) q79
                                     have q81 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q80 2
                                     have q89 := fun (q1 : ¬0 < self s) => have q76 := (fun (q74 : ¬Tropic.Good q4 true true (self s)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 q21 _) q74) :); have q77 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                                       (Tropic.spot_intro q4 q12 9 (self s) 15 rfl rfl) (Classical.byContradiction q76) :); have q78 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q77 2 :);
                                       have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q73) _ (Tropic.Lin.plus _ _ _ _ _ q78 _ q81) :); have q84 := (fun (q69 : ¬Tropic.Good q4 true true q8) =>
                                       Tropic.Lin.finish q4 q12 true q8 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q4 q12 7 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 15 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
                                       (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) 2)
                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) 2))) q82 0 (@Tropic.checked q4 q12 _ 15 rfl rfl) q69 :); have q87 := (fun (q65 : Tropic.Good q4 true false (nu s)) =>
                                       have q68 := (Tropic.Step.prod_sign q4 (t s) (nu s) q8 rfl false false (Classical.byContradiction q52) q65 :); have q85 := (Tropic.Step.sign_zero _ _ q68 (Classical.byContradiction q84) :);
                                       (Tropic.Step.prod_nz q4 (t s) (nu s) q8 rfl q23 (Tropic.Step.cmp_link _ q47 _ _ q66 q67) q85 :) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q64) (Tropic.Step.sign_cover _ _ q87) :)
                                     exact Classical.byContradiction q89)

theorem m_bounds (n : ℕˢ) : (n:ℝˢ) * s.t ≤ s.m n ∧ (s.m n : ℝˢ) < (n:ℝˢ) * s.t + 1 := by
  (suffices q0 : ∀ (n : ℕ) (s : Stamp), Nat.cast n * s.t ≤ Nat.cast (Stamp.m s n) ∧ Nat.cast (Stamp.m s n) < Nat.cast n * s.t + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast n) (t s)
      have q17 := fun (q10 : ShelfModel.Stage) => have q15 := (fun (q11 : ShelfModel.Sample → Stamp) (q12 : Rep q10 s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q11
        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.t) _ (fixed ℝ) _ q13 (@Transfer.tr_std q10 Type ℝ) :); (Transfer.doneBase q10 _ q14 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Stamp) q15 :)
      let q21 := hnatCast n * t s
      have q35 := fun (q23 : ShelfModel.Stage) => have q33 := (fun (q24 : ShelfModel.Sample → Stamp) (q25 : Rep q23 s q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q31 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q23 n q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q26 q28 q27 :);
        have q30 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Stamp.m ρ.1.2 ρ.2) _ (fixed ℕ) _ q29 (@Transfer.tr_std q23 Type ℕ) :); (Transfer.doneBase q23 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23 Type ℕ) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Stamp) q33 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q48 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (t s) _ (fun i => (q4 i).t) q9 q19 :); have q22 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => Nat.cast (q2 i) * (q4 i).t) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q20) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q2 q18 q3) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m s n) _ (fun i => Stamp.m (q4 i) (q2 i)) (@Transfer.Prog.models_empty q1) q36 :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (m s n)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (m s n)) _ (fun i => Nat.cast (Stamp.m (q4 i)
        (q2 i))) q22 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (m s n)) _ (fun i => Nat.cast (Stamp.m (q4 i) (q2 i)))
        (@Transfer.Prog.models_empty q1) q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q21 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q22 (@Transfer.tr_std q1 ℝ _)) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q21 + 1) _ (fun i => Nat.cast (q2 i) * (q4 i).t + 1) q41 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q43 :); have q46 := (fun
        (q45 : ShelfModel.Sample) => q0 (q2 q45) (q4 q45) :); have q47 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q40 q44) q46 :); (Transfer.doneBase q1 _ q47 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Stamp) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
      exact Transfer.doneClose _ _ q52); clear s m_bounds n; intro n s)
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by positivity) s.t_pos.le)⟩

end Slot
end OAI.NumberTheory.RankCircuits.Square
