-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Skew
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Activate

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

/-- Number of blocks. -/
abbrev repeats := QN 509700000

abbrev Block := HFin repeats
abbrev Dot := Block ×ᵢ Pairing

variable {G : Scale}

abbrev rich (G : Scale) := G.res locTier.v
/-- Precision for the pre-quantization bay. -/
abbrev pearl (G : Scale) := G.res (Q 509100000)
abbrev ruby (G : Scale) := G.res (Q 509300000)
abbrev spark := Q 509300002

theorem reps : 0 < repeats := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := fixed ℝ
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 := Tropic.Step.zero q4
                                  let q6 := Q 509700000
                                  let q7 : (Hy ℝ) := hnatCast (QN 509700000)
                                  have q11 := Tropic.Op.aliasEq q4 (hnatCast 0) q5 Cash.NSARules.nat_zero
                                  have q12 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
                                  have q13 := Tropic.X.NF.scale q4 q5 (hnatCast 0) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q11 rfl q12
                                  let q14 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                  let q15 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q14
                                  have q16 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15
                                  have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 (hnatCast 0)) (Tropic.X.NF.atom q4 q7) q13 q16
                                  have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
                                    (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q25 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15
                                  have q26 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6
                                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6
                                    (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q15 q24 q25
                                  have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q6) (Tropic.X.NF.atom q4 q7) (Tropic.X.NF.atom q4 q6) q26
                                  have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 q6) (@QN_cast _))
                                  have q29 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                                    (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))))
                                  have q30 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q21 q29
                                  have q34 := fun (q1 : ¬0 < repeats) => have q10 := (fun (q8 : ¬Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q4 _ _ _ _) q8) :);
                                    have q18 := (Tropic.X.D.good _ _ q7 _ _ _ q17 (Classical.byContradiction q10) :); have q20 := (Tropic.X.D.negate q4 true q7 q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4)
                                    (⟨0, 1, 0⟩) q14) q18 q19 :); have q22 := (Tropic.X.D.doneNeg q4 true q7 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q14) q15 q20 (Tropic.X.NF.atom q4 q7) q21 :);
                                    have q23 := (Tropic.X.D.good q4 true q6 true q7 q15 (Tropic.X.NF.atom q4 q7) q22 :); have q31 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q23 q19)
                                    (Tropic.X.D.good _ _ q6 _ _ _ q27 q28) q30 :); have q32 := (Tropic.X.D.doneNeg _ _ _ _ _ q31 (Tropic.X.NF.atom q4 q6) q24 :);
                                    (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q5 q6) (@And.left _ _ (@Q_large _)) q32 :)
                                  exact Classical.byContradiction q34)
def first : Block := @Transfer.Prog.read (@Subtype ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))) (fun ρ => Fin (delta% (delta% ρ.1).2)) (fun ρ =>
  ⟨0, ((fun hpb0 => (by
                         (set_option backward.isDefEq.respectTransparency false in
                          exact @Subtype.property ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                            0 < ρ.2) hpb0))) : ∀ (ρ : @Subtype ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2)) ρ⟩) (@Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2)) (0 < repeats) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          exact reps))) Block (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q15 := (fun
                            (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                            ρ.1.2 < ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509700000) _ (fun i => q2
                            (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (@Transfer.Prog.models_assumeProof q7.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) reps (fun i => ⟨PUnit.unit, q2 (q7.run i)⟩) q8 q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q7.run i))
                            (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (@Transfer.Prog.fits q7.stage
                            ({ ρ : (_ : PUnit.{1}) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Fin ρ.1.2) (fun ρ => ⟨0, ρ.2⟩) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats)
                            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) reps) Block (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩) q10 q12 :); (Transfer.doneBase q7.stage _ q13 :) :);
                            (Transfer.dischargeProof _ _ _ reps _ q6 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                          exact Transfer.doneClose _ _ q17))

def dot (u : Pairing) : Dot := ipair first u

/-- Read from first block. -/
def ink (r : Reads) : HFinset Dot :=
  @Transfer.Prog.read (@Sigma (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))) (fun ρ => Finset (Bool × Fin
    (delta% (delta% (delta% ρ.1).1).2)))) (fun ρ => Finset (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Finset.map {
     toFun := fun u => (⟨0, ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) hpb0.fst
       exact @Subtype.property ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2)
         (⟨⟨PUnit.unit, hpb0.fst.val.snd⟩, q1⟩)))) : ∀ (ρ : @Sigma (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))) (fun ρ => Finset (Bool × Fin (delta% (delta% (delta% ρ.1).1).2)))), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) ((delta% (delta% (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.1).2).1).2))) ρ⟩, u), inj' := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q4 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) hpb0.fst
       have q5 := @Subtype.property ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (⟨⟨PUnit.unit, hpb0.fst.val.snd⟩, q4⟩)
       let q6 : (Fin hpb0.fst.val.snd) := ⟨0, q5⟩
       exact fun (q1 : Bool × Fin hpb0.fst.val.fst.snd) (q2 : Bool × Fin hpb0.fst.val.fst.snd) (q3 : (q6, q1) = (q6, q2)) => @congrArg _
         (Bool × Fin hpb0.fst.val.fst.snd) _ _ Prod.snd q3))) : ∀ (ρ : @Sigma (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))) (fun ρ => Finset (Bool × Fin (delta% (delta% (delta% ρ.1).1).2)))), ∀ (x4 : Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)), ∀ (x5 : Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)), (@Eq (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ((fun u => (⟨0, first._proof_1 ⟨⟨PUnit.unit, (delta% (delta% (delta% ρ.1).1).2)⟩, (delta% ρ.1).2⟩⟩, u)) x4) ((fun u => (⟨0, first._proof_1 ⟨⟨PUnit.unit, (delta% (delta% (delta% ρ.1).1).2)⟩, (delta% ρ.1).2⟩⟩, u)) x5)) → @Eq (Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (@Prod.snd (Fin (delta% (delta% (delta% ρ.1).1).2)) (Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ((fun u => (⟨0, first._proof_1 ⟨⟨PUnit.unit, (delta% (delta% (delta% ρ.1).1).2)⟩, (delta% ρ.1).2⟩⟩, u)) x4)) (@Prod.snd (Fin (delta% (delta% (delta% ρ.1).1).2)) (Bool × Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) ((fun u => (⟨0, first._proof_1 ⟨⟨PUnit.unit, (delta% (delta% (delta% ρ.1).1).2)⟩, (delta% ρ.1).2⟩⟩, u)) x5))) ρ } (delta% ρ.2)) (@Transfer.Prog.push (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2))) (fun ρ => Finset (Bool × Fin (delta% (delta% (delta% ρ.1).1).2))) Reads (@Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% ρ.2)) (0 < repeats) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact id reps))) r) (HFinset Dot) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q35 := id reps
       have q43 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q41 := (fun (q2 : ShelfModel.Sample → ℕ)
         (q3 : Rep q1 (QN 509700000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q40 := (fun (q7 : Reidx q1)
         (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q7.stage)
         (@Transfer.tr_std q7.stage Type Bool) :); have q38 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage (QN 506000000) q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q9
         (@Transfer.Prog.models_empty q7.stage) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin
         (q9 i)) q11 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q9 i))
         (@Transfer.Prog.models_empty q7.stage) q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q37 := (fun (q18 : Reidx q7.stage) (q19 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q9
         (q18.run i)))) (q20 : Rep q18.stage r q19) => have q22 := (fun (q21 : ShelfModel.Sample) => q8 (q18.run q21) :); have q23 := (@Transfer.Prog.models_assumeProof q18.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _
         (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)) (id reps) (fun i => ⟨⟨PUnit.unit, q9 (q18.run i)⟩, q2 (q7.run
         (q18.run i))⟩) q22 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q9 q10 q18)) (@Rep.reidx _ _ _ _ _
         (@Rep.reidx q1 _ _ _ q2 q3 q7) q18)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ r _ q19 q23 q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _
         (fun i => q2 (q7.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q7) q18) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ Block _ (fun i => Fin (q2 (q7.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _
         (fun i => Bool) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Bool) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q9 (q18.run i))) q28
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ q9 q10 q18))) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q9 (q18.run i))) q27 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Dot _ (fun i => Fin (q2 (q7.run (q18.run i))) × Bool × Fin (q9 (q18.run i)))
         (@Transfer.Prog.models_empty q18.stage) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q33 :); have q36 := (@Transfer.Prog.fits q18.stage
         ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
         (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk
         (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
         Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
         (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
         (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty
         (QN (OfNat.ofNat (nat_lit 506000000)))) (QN (OfNat.ofNat (nat_lit 509700000)))) q35) r) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q9 (q18.run i)⟩, q2 (q7.run (q18.run i))⟩, q8 (q18.run i)⟩, q19 i⟩) q24 q34 :);
         (Transfer.doneBase q18.stage _ q36 :) :); (Transfer.discharge _ _ Reads _ _ q17 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q38 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q6 q40 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
       exact Transfer.doneClose _ _ q43))

def full : Reads := oppSet ∅

@[simp] theorem ink_empty : ink ∅ = ∅ := by (suffices q0 : ∀ (capture : ℕ), ∀ (x2 : ℕ), ∀ (x3 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), @Eq (Finset (Fin capture × Bool × Fin x2))
                                               (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x2⟩, capture⟩, x3⟩, ∅⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, x2⟩, capture⟩, x3⟩, ∅⟩ } ∅) ∅ from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q21 := GermKit.U.standard Type
                                                let q32 : (NSA.Obj.El Reads) := ∅
                                                let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)
                                                have q48 := id reps
                                                have q57 := fun (q11 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11) (@Transfer.tr_std q11 ℕ 0) :);
                                                  have q55 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 (QN 509700000) q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q12 q14 q13 :);
                                                  have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q53 := (fun (q17 : Reidx q11) (q18 : ∀ (i : ShelfModel.Sample), 0 < q12 (q17.run i)) =>
                                                  have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q51 := (fun
                                                  (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage (QN 506000000) q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q19
                                                  (@Transfer.Prog.models_empty q17.stage) q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Bank _
                                                  (fun i => Fin (q19 i)) q22 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Pairing _
                                                  (fun i => Bool × Fin (q19 i)) (@Transfer.Prog.models_empty q17.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q27 :); have q50 := (fun
                                                  (q29 : Reidx q17.stage) (q30 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q19 (q29.run i)))) (q31 : Rep q29.stage q32 q30) => have q34 := (fun (q33 : ShelfModel.Sample) => q18
                                                  (q29.run q33) :); have q36 := (@Transfer.Prog.models_assumeProof q29.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q35 (id reps) (fun i => ⟨⟨PUnit.unit, q19 (q29.run i)⟩, q12
                                                  (q17.run (q29.run i))⟩) q34 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                  (@Rep.reidx _ _ _ _ q19 q20 q29)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q11 _ _ _ q12 q13 q17) q29)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Finset
                                                  (Bool × Fin ρ.1.1.2)) Reads _ q32 _ q30 q36 q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q12 (q17.run (q29.run i)))
                                                  (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q13 q17) q29) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :);
                                                  have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Block _ (fun i => Fin (q12 (q17.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q39 :);
                                                  have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type Bool) :);
                                                  have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Bank _ (fun i => Fin (q19 (q29.run i))) q41 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                  (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ q19 q20 q29))) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :);
                                                  have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Pairing _ (fun i => Bool × Fin (q19 (q29.run i))) q40 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Dot _ (fun i => Fin (q12 (q17.run (q29.run i))) × Bool × Fin (q19 (q29.run i)))
                                                  (@Transfer.Prog.models_empty q29.stage) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q46 :); have q49 := (@Transfer.Prog.fits q29.stage
                                                  ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
                                                  (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)
                                                  (@Function.Embedding.mk (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0
                                                  ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                  (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2)
                                                  (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset
                                                  (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat (nat_lit 0) < ρ.2) (OfNat.ofNat
                                                  (nat_lit 0) < repeats) q35 q48) q32) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q19 (q29.run i)⟩, q12 (q17.run (q29.run i))⟩, q18 (q29.run i)⟩, q30 i⟩) q37 q47 :);
                                                  (Transfer.doneBase q29.stage _ q49 :) :); (Transfer.discharge _ _ Reads _ _ q28 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q51 :) :);
                                                  (Transfer.dischargeProof _ _ _ (id reps) _ q16 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q55 :)
                                                have q80 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                  have q78 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 q6 q3 :);
                                                  have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q76 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) => have q74 := (fun (q9 : Reidx q1)
                                                  (q10 : ∀ (i : ShelfModel.Sample), 0 < q2 (q9.run i)) => have q58 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q35 q48 (fun i =>
                                                  ⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩) q10 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                  (@Rep.reidx q1 _ _ _ q4 q5 q9)) (@Rep.reidx q1 _ _ _ q2 q3 q9)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Bit _ (fun i => Bool)
                                                  (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Bank _ (fun i => Fin (q4 (q9.run i))) q59
                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q4 q5 q9))) :);
                                                  have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Pairing _ (fun i => Bool × Fin (q4 (q9.run i)))
                                                  (@Transfer.Prog.models_empty q9.stage) q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Pairing) _ q62 :);
                                                  have q64 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ q32 _ (fun i => ∅) q58 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (Transfer.doneClose _ _ q57) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Block _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage)
                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :);
                                                  have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Pairing _ (fun i => Bool × Fin (q4 (q9.run i))) q66 q61 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ Dot _ (fun i => Fin (q2 (q9.run i)) × Bool × Fin (q4 (q9.run i)))
                                                  (@Transfer.Prog.models_empty q9.stage) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Dot) _ q69 :); have q72 := (fun
                                                  (q71 : ShelfModel.Sample) => q0 _ (q4 (q9.run q71)) (q10 q71) :); have q73 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (ink q32) _ _ _ q65 q70) q72 :);
                                                  (Transfer.doneBase q9.stage _ q73 :) :); (Transfer.dischargeProof _ _ _ (id (id reps)) _ q8 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q76 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
                                                exact Transfer.doneClose _ _ q80); intro capture capture capture); simp
@[simp] theorem mem_ink (u) (r : Reads) : dot u ∈ ink r ↔ u ∈ r := by
  (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), ∀ (x6 : Finset (Bool × Fin x4)), ∀ (x7 : @LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) capture), ∀ (x8 : Bool × Fin x4), @Iff (@Membership.mem (Fin capture × Bool × Fin x4) (Finset (Fin capture × Bool × Fin x4)) _
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x5⟩, x6⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x5⟩, x6⟩ } x6) (⟨0, first._proof_1 ⟨⟨PUnit.unit, capture⟩, x7⟩⟩, x8)) (x8 ∈ x6) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN 509700000
      let q12 := GermKit.U.standard Type
      let q66 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) q4
      have q79 := id reps
      have q88 := fun (q44 : ShelfModel.Stage) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q44) (@Transfer.tr_std q44 ℕ 0) :); have q86 := (fun
        (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q44 q4 q45) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q45 q47 q46 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q48 :);
        have q84 := (fun (q50 : Reidx q44) (q51 : ∀ (i : ShelfModel.Sample), 0 < q45 (q50.run i)) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q50.stage)
        (@Transfer.tr_std q50.stage Type Bool) :); have q82 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q50.stage (QN 506000000) q52) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q52
        (@Transfer.Prog.models_empty q50.stage) q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bank _ (fun i => Fin (q52 i)) q54 q56 :);
        have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Pairing _ (fun i => Bool × Fin (q52 i)) (@Transfer.Prog.models_empty q50.stage) q58 :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q59 :); have q81 := (fun (q61 : Reidx q50.stage) (q62 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q52 (q61.run i)))) (q63 : Rep q61.stage r q62) =>
        have q65 := (fun (q64 : ShelfModel.Sample) => q51 (q61.run q64) :); have q67 := (@Transfer.Prog.models_assumeProof q61.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q66 (id reps) (fun i => ⟨⟨PUnit.unit, q52
        (q61.run i)⟩, q45 (q50.run (q61.run i))⟩) q65 (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q52 q53 q61))
        (@Rep.reidx _ _ _ q4 _ (@Rep.reidx q44 _ _ q4 q45 q46 q50) q61)) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ r _ q62 q67 q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ repeats _ (fun i => q45 (q50.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q46 q50) q61) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Block _ (fun i => Fin (q45 (q50.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bit _
        (fun i => Bool) (@Transfer.Prog.models_empty q61.stage) (@Transfer.tr_std q61.stage Type Bool) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bank _ (fun i => Fin (q52 (q61.run i))) q72
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ _ q52 q53 q61))) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Pairing _ (fun i => Bool × Fin (q52 (q61.run i))) q71 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Dot _ (fun i => Fin (q45 (q50.run (q61.run i))) × Bool × Fin (q52 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) q76 :); have q78 := (Transfer.Prog.rep_readType _
        (fun ρ => Finset ρ.2) _ _ q77 :); have q80 := (@Transfer.Prog.fits q61.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset
        (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)
        (@Function.Embedding.mk (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (x8 : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) x8) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
        (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q66 q79) r) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q61.run i)⟩, q45 (q50.run (q61.run i))⟩, q51 (q61.run i)⟩, q62 i⟩) q68 q78 :); (Transfer.doneBase q61.stage _ q80 :) :);
        (Transfer.discharge _ _ Reads _ _ q60 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50.stage Type ℕ) q82 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q49 q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type ℕ) q86 :)
      have q111 := fun (q95 : ShelfModel.Stage) => have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q95) (@Transfer.tr_std q95 ℕ 0) :); have q109 := (fun
        (q96 : ShelfModel.Sample → ℕ) (q97 : Rep q95 q4 q96) => have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q96 q98 q97 :); have q100 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q99 :);
        have q108 := (fun (q101 : Reidx q95) (q102 : ∀ (i : ShelfModel.Sample), 0 < q96 (q101.run i)) => have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q96 (q101.run i))
        (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q97 q101) :); have q104 := (@Transfer.Prog.models_assumeProof q101.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q4) reps (fun i => ⟨PUnit.unit, q96 (q101.run i)⟩) q102 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q96 (q101.run i))
        (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q97 q101) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q105 :); have q107 := (@Transfer.Prog.fits q101.stage
        ({ ρ : (_ : PUnit.{1}) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Fin ρ.1.2) (fun ρ => ⟨0, ρ.2⟩) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q4) reps) Block (fun i => ⟨⟨PUnit.unit, q96 (q101.run i)⟩, q102 i⟩) q104 q106 :); (Transfer.doneBase q101.stage _ q107 :) :); (Transfer.dischargeProof _ _ _ reps _ q100 q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℕ) q109 :)
      have q139 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q137 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 q7 q3 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q8 :); have q135 := (fun
        (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 (QN 506000000) q5) => have q133 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), 0 < q2 (q10.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bit _
        (fun i => Bool) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type Bool) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bank _ (fun i => Fin (q5 (q10.run i))) q13
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ _ q5 q6 q10))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Pairing _ (fun i => Bool × Fin (q5 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Finset ρ.2) _ _ q16 :); have q132 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q5 (q10.run (q18.run i))))) (q20 : Rep q18.stage r q19) => have q21 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q10.run
        (q18.run i))) q21 (Rep.reidx (Rep.reidx q3 q10) q18) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q130 := (fun (q24 : Reidx q18.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q2 (q10.run
        (q18.run (q24.run i)))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type Bool) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q5 (q10.run (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q18) q24) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bank _ (fun i => Fin (q5 (q10.run (q18.run (q24.run i))))) q26 q28 :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q129 := (fun (q31 : Reidx q24.stage) (q32 : (i : ShelfModel.Sample) → Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i))))))
        (q33 : Rep q31.stage u q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q18) q24) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q10.run (q18.run (q24.run
        (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Block _ (fun i => Fin (q2
        (q10.run (q18.run (q24.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q31.stage)
        (@Transfer.tr_std q31.stage Type Bool) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Bank _ (fun i => Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) q38 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q18) q24) q31))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Pairing _ (fun i => Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) q37 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Dot _ (fun i => Fin (q2 (q10.run (q18.run (q24.run (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i))))))
        (@Transfer.Prog.models_empty q31.stage) q42 :); have q90 := (fun (q89 : ShelfModel.Sample) => q11 (q18.run (q24.run (q31.run q89))) :); have q91 := (@Transfer.Prog.models_assumeProof q31.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
        (fun ρ => 0 < ρ.2) _ q66 q79 (fun i => ⟨⟨PUnit.unit, q5 (q10.run (q18.run (q24.run (q31.run i))))⟩, q2 (q10.run (q18.run (q24.run (q31.run i))))⟩) q90 (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q18) q24) q31)) q34) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads _ r _ (fun i => q19 (q24.run (q31.run i))) q91 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q19 q20 q24) q31) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ q92 :);
        have q94 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Dot) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Dot) (ink r) (fun i => ⟨PUnit.unit, Fin (q2
        (q10.run (q18.run (q24.run (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Finset.map (Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (Fin (q2 (q10.run
        (q18.run (q24.run (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (@Function.Embedding.mk (Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (Fin (q2 (q10.run (q18.run (q24.run
        (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (fun (x55 : Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) => @Prod.mk (Fin (q2 (q10.run (q18.run (q24.run (q31.run i)))))) (Bool × Fin (q5
        (q10.run (q18.run (q24.run (q31.run i)))))) (@Fin.mk (q2 (q10.run (q18.run (q24.run (q31.run i))))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q2
        (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q11 (@Reidx.run
        (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i))))) (q19 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q2 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i))))) (q19 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))).1.2).2)) x55)
        (fun x x_1 e => congrArg Prod.snd e)) (q19 (q24.run (q31.run i)))) q43 q93 :); have q113 := (fun (q112 : ShelfModel.Sample) => q25 (q31.run q112) :); have q114 := (@Transfer.Prog.models_assumeProof q31.stage ((_ : PUnit.{1}) × ℕ)
        (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) reps (fun i => ⟨PUnit.unit, q2 (q10.run (q18.run (q24.run (q31.run i))))⟩) q113 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q31.stage) q34) :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q114 :); have q116 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2) Block (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Block) Pairing) first (fun i => ⟨⟨PUnit.unit, Fin (q2 (q10.run (q18.run
        (q24.run (q31.run i)))))⟩, Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))⟩) (fun (i : ShelfModel.Sample) => @Fin.mk (q2 (q10.run (q18.run (q24.run (q31.run i))))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun
        (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i))).2)) q41 q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Pairing _ u _ q32 q116 q33 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Block Pairing first u) _ q117 :); have q119 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
        (fun ρ => ρ.1.2) Dot (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Dot) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Dot) (ink r)) (dot u) (fun (i : ShelfModel.Sample) =>
        @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, Fin (q2 (q10.run (q18.run (q24.run (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))⟩) (@Finset.map (Bool × Fin (q5 (q10.run (q18.run
        (q24.run (q31.run i)))))) (Fin (q2 (q10.run (q18.run (q24.run (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (@Function.Embedding.mk (Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (Fin (q2
        (q10.run (q18.run (q24.run (q31.run i))))) × Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (fun (x63 : Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) => @Prod.mk (Fin (q2 (q10.run (q18.run (q24.run
        (q31.run i)))))) (Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (@Fin.mk (q2 (q10.run (q18.run (q24.run (q31.run i))))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk
        (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q2
        (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q11 (@Reidx.run
        (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i))))) (q19 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q5 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q2 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q11 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i))))) (q19 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))).1.2).2)) x63)
        (fun x x_1 e => congrArg Prod.snd e)) (q19 (q24.run (q31.run i))))) (fun (i : ShelfModel.Sample) => @Prod.mk (Fin (q2 (q10.run (q18.run (q24.run (q31.run i)))))) (Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i)))))) (@Fin.mk
        (q2 (q10.run (q18.run (q24.run (q31.run i))))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0)
        (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q10 (@Reidx.run (@Reidx.stage q1 q10) q18 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q10) q18) q24 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i)))))) (q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q10) q18) q24) q31 i))).2)) (q32 i)) q94 q118 :);
        have q120 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Pairing _ (fun i => Bool × Fin (q5 (q10.run (q18.run (q24.run (q31.run i))))))
        (@Transfer.Prog.models_empty q31.stage) q40 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ r _ (fun i => q19 (q24.run (q31.run i))) q121 (Rep.reidx (@Rep.reidx _ _ _ r q19 q20 q24) q31) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ u _ q32 q122 q33 :); have q124 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q123 :); have q127 := (fun (q125 : ShelfModel.Sample) => q0 _ (q5
        (q10.run (q18.run (q24.run (q31.run q125))))) (q11 (q18.run (q24.run (q31.run q125)))) (q19 (q24.run (q31.run q125))) (q25 (q31.run q125)) (q32 q125) :); have q128 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q120 q124) q127 :);
        (Transfer.doneBase q31.stage _ q128 :) :); (Transfer.discharge _ _ Pairing _ _ q30 q129 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q23 q130 :) :); (Transfer.discharge _ _ Reads _ _ q17 q132 :) :);
        (Transfer.dischargeProof _ _ _ (id (id reps)) _ q9 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q137 :)
      exact Transfer.doneClose _ _ q139); clear u r; intro capture capture capture r capture u); simp
@[simp] theorem mem_full (u : Pairing) : u ∈ full := by (suffices q0 : ∀ (capture : ℕ) (capture_1 : Finite (Bool × Fin capture)) (u : Bool × Fin capture), u ∈ Set.Finite.toFinset (oppSet._proof_1
                                                           ⟨⟨⟨PUnit.unit, Bool × Fin capture⟩, ∅⟩, capture_1⟩) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q4 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
                                                            let q5 := GermKit.U.standard Type
                                                            let q31 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Pairing
                                                            have q45 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                              (@Transfer.tr_std q1 Type Bool) :); have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _
                                                              (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q11 :);
                                                              have q41 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Finite (Bool × Fin (q2 (q13.run i)))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _
                                                              (fun i => Bool) (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i =>
                                                              Fin (q2 (q13.run i))) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage)
                                                              (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q40 := (fun (q18 : Reidx q13.stage)
                                                              (q19 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q13.run (q18.run i)))) (q20 : Rep q18.stage u q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _
                                                              (fun i => Bool) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Bool) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i =>
                                                              q2 (q13.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q13) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
                                                              have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q13.run (q18.run i)))) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q18.run i))))
                                                              (@Transfer.Prog.models_empty q18.stage) q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q14 (q18.run q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@HFinset.instEmptyCollectionEl._proof_1 Pairing) _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ ∅ _ (fun i => ∅) q26 q29 :);
                                                              have q32 := (@Transfer.Prog.models_assumeProof q18.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                              (fun ρ => Finset ρ.2) (HFinset Pairing) q31 ∅) q4 (fun i => ⟨⟨PUnit.unit, Bool × Fin (q2 (q13.run (q18.run i)))⟩, ∅⟩) q28 q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@oppSet._proof_2 _ q4 ∅) _ q32 :); have q34 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing) q31 full (fun i =>
                                                              ⟨PUnit.unit, Bool × Fin (q2 (q13.run (q18.run i)))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q2 (q13.run (q18.run i)))⟩, ∅⟩, q14
                                                              (q18.run i)⟩)) q26 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ u _ q19 q34 q20 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                              ρ.2 ∈ ρ.1.2) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 _ (q14 (q18.run q37)) (q19 q37) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q36 q38) :) :);
                                                              (Transfer.discharge _ _ Pairing _ _ q17 q40 :) :); (Transfer.dischargeProof _ _ _ (id q4) _ (Transfer.tr_fact (IsHFinite Pairing) _ q12) q41 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
                                                            exact Transfer.doneClose _ _ q45); clear u; intro capture capture u); simp
@[simp] theorem ink_singleton (u : Pairing) : ink {u} = {dot u} := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℕ), ∀ (x4 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), ∀ (x5 : Bool × Fin x3), ∀ (x6 : @LT.lt ℕ _
                                                                         (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), @Eq (Finset (Fin capture × Bool × Fin x3))
                                                                         (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x3⟩, capture⟩, x4⟩, {x5}⟩⟩, u), inj' := ink._proof_6
                                                                                         ⟨⟨⟨⟨PUnit.unit, x3⟩, capture⟩, x4⟩, {x5}⟩ } {x5}) ({(⟨0, first._proof_1 ⟨⟨PUnit.unit, capture⟩, x6⟩⟩, x5)}) from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          let q4 := QN 509700000
                                                                          let q7 := QN 506000000
                                                                          let q13 := GermKit.U.standard Type
                                                                          let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q7) q4
                                                                          have q60 := id reps
                                                                          have q69 := fun (q25 : ShelfModel.Stage) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25)
                                                                            (@Transfer.tr_std q25 ℕ 0) :); have q67 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q25 q4 q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ repeats _ q26 q28 q27 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q29 :); have q65 := (fun (q31 : Reidx q25)
                                                                            (q32 : ∀ (i : ShelfModel.Sample), 0 < q26 (q31.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool)
                                                                            (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type Bool) :); have q63 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q31.stage q7 q33) =>
                                                                            have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q33 (@Transfer.Prog.models_empty q31.stage) q34 :); have q37 := (Transfer.Prog.rep_readType _
                                                                            (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q33 i)) q35 q37 :);
                                                                            have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i =>
                                                                            Bool × Fin (q33 i)) (@Transfer.Prog.models_empty q31.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q40 :); have q62 := (fun
                                                                            (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q33 (q42.run i)))) (q44 : Rep q42.stage (I := Reads) (α := fun
                                                                            (i : ShelfModel.Sample) => Finset (Bool × Fin (q33 (q42.run i)))) {u} q43) => have q46 := (fun (q45 : ShelfModel.Sample) => q32 (q42.run q45) :);
                                                                            have q48 := (@Transfer.Prog.models_assumeProof q42.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q47 (id reps) (fun i => ⟨⟨PUnit.unit, q33
                                                                            (q42.run i)⟩, q26 (q31.run (q42.run i))⟩) q46 (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _
                                                                            (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q7 q33 q34 q42)) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx q25 _ _ q4 q26 q27 q31) q42)) :);
                                                                            have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ ({u}) _ q43 q48 q44 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                            ℕ) (fixed ℕ) _ repeats _ (fun i => q26 (q31.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q27 q31) q42) :);
                                                                            have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q26
                                                                            (q31.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool)
                                                                            (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type Bool) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i =>
                                                                            Fin (q33 (q42.run i))) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage)
                                                                            (@Rep.reidx _ _ _ q7 q33 q34 q42))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q33 (q42.run i))) q52 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :);
                                                                            have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _ (fun i => Fin (q26 (q31.run (q42.run i))) × Bool × Fin (q33 (q42.run i)))
                                                                            (@Transfer.Prog.models_empty q42.stage) q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q58 :);
                                                                            have q61 := (@Transfer.Prog.fits q42.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ =>
                                                                            Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset
                                                                            (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk (Bool × Fin ρ.1.1.1.2)
                                                                            (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (x8 : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk
                                                                            (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0)
                                                                            (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) x8)
                                                                            (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
                                                                            (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof
                                                                            ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q47 q60) {u})
                                                                            (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q33 (q42.run i)⟩, q26 (q31.run (q42.run i))⟩, q32 (q42.run i)⟩, q43 i⟩) q49 q59 :);
                                                                            (Transfer.doneBase q42.stage _ q61 :) :); (Transfer.discharge _ _ Reads _ _ q41 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                            (@Transfer.tr_std q31.stage Type ℕ) q63 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q30 q65 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q67 :)
                                                                          have q103 := fun (q87 : ShelfModel.Stage) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q87)
                                                                            (@Transfer.tr_std q87 ℕ 0) :); have q101 := (fun (q88 : ShelfModel.Sample → ℕ) (q89 : Rep q87 q4 q88) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ repeats _ q88 q90 q89 :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q91 :); have q100 := (fun (q93 : Reidx q87)
                                                                            (q94 : ∀ (i : ShelfModel.Sample), 0 < q88 (q93.run i)) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q88 (q93.run i))
                                                                            (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q89 q93) :); have q96 := (@Transfer.Prog.models_assumeProof q93.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) _
                                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) reps (fun i => ⟨PUnit.unit, q88 (q93.run i)⟩) q94 q95 :);
                                                                            have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q88 (q93.run i)) (@Transfer.Prog.models_empty q93.stage)
                                                                            (Rep.reidx q89 q93) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q97 :); have q99 := (@Transfer.Prog.fits q93.stage
                                                                            ({ ρ : (_ : PUnit.{1}) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Fin ρ.1.2) (fun ρ => ⟨0, ρ.2⟩) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                                            0 < ρ.2) (0 < repeats) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) reps) Block (fun i => ⟨⟨PUnit.unit, q88
                                                                            (q93.run i)⟩, q94 i⟩) q96 q98 :); (Transfer.doneBase q93.stage _ q99 :) :); (Transfer.dischargeProof _ _ _ reps _ q92 q100 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 Type ℕ) q101 :)
                                                                          have q125 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                            (@Transfer.tr_std q1 ℕ 0) :); have q123 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ repeats _ q2 q8 q3 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q121 := (fun (q5 : ShelfModel.Sample → ℕ)
                                                                            (q6 : Rep q1 q7 q5) => have q119 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 0 < q2 (q11.run i)) => have q14 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type Bool) :);
                                                                            have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q5 (q11.run i))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ q7 q5 q6 q11))) :);
                                                                            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q118 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Bool × Fin
                                                                            (q5 (q11.run (q17.run i)))) (q19 : Rep q17.stage u q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
                                                                            (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℕ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i =>
                                                                            q2 (q11.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q3 q11) q17) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q116 := (fun
                                                                            (q23 : Reidx q17.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q2 (q11.run (q17.run (q23.run i)))) => have q71 := (fun (q70 : ShelfModel.Sample) => q12 (q17.run
                                                                            (q23.run q70)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q5 (q11.run (q17.run (q23.run i))))
                                                                            (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q17) q23) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                            (fixed ℕ) _ q4 _ (fun i => q2 (q11.run (q17.run (q23.run i)))) q72 (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q23) :);
                                                                            have q74 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q47 q60 (fun i => ⟨⟨PUnit.unit, q5 (q11.run (q17.run
                                                                            (q23.run i)))⟩, q2 (q11.run (q17.run (q23.run i)))⟩) q71 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool)
                                                                            (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Bool) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i =>
                                                                            Fin (q5 (q11.run (q17.run (q23.run i))))) q75 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                            (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q17) q23))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q5 (q11.run (q17.run (q23.run i)))))
                                                                            (@Transfer.Prog.models_empty q23.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) Pairing _ u _ (fun i => q18 (q23.run i)) q78
                                                                            (Rep.reidx q19 q23) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 Pairing u) _ q79 :);
                                                                            have q81 := (@Transfer.Prog.models_push q23.stage ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Finset
                                                                            (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) q47 q60) ({u}) (fun i => ⟨⟨⟨PUnit.unit, q5
                                                                            (q11.run (q17.run (q23.run i)))⟩, q2 (q11.run (q17.run (q23.run i)))⟩, q12 (q17.run (q23.run i))⟩) (fun i => {q18 (q23.run i)}) q74 q80 :);
                                                                            have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _
                                                                            (fun i => Fin (q2 (q11.run (q17.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q23))) :); have q84 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q5 (q11.run (q17.run (q23.run i))))) q83 q77 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                            ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _ (fun i => Fin (q2 (q11.run (q17.run (q23.run i)))) × Bool × Fin (q5
                                                                            (q11.run (q17.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q85 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i =>
                                                                            q2 (q11.run (q17.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q23) :);
                                                                            have q105 := (@Transfer.Prog.models_assumeProof q23.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                            (fixed ℕ) Transfer.Prog.empty q4) reps (fun i => ⟨PUnit.unit, q2 (q11.run (q17.run (q23.run i)))⟩) q24 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                            (Transfer.doneClose _ _ q103) _ q105 :); have q107 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Block
                                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Block) Pairing) first
                                                                            (fun i => ⟨⟨PUnit.unit, Fin (q2 (q11.run (q17.run (q23.run i))))⟩, Bool × Fin (q5 (q11.run (q17.run (q23.run i))))⟩) (fun (i : ShelfModel.Sample) => @Fin.mk (q2
                                                                            (q11.run (q17.run (q23.run i)))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                                                            @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun
                                                                            (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q11 (@Reidx.run (@Reidx.stage q1 q11) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q11) q17) q23 i)))))
                                                                            (q24 i)).2)) q84 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ u _ (fun i => q18 (q23.run i)) q107 (Rep.reidx q19 q23) :);
                                                                            have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Block Pairing first u) _ q108 :); have q110 := (@Transfer.Prog.models_push q23.stage
                                                                            ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) Dot (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Dot) (dot u) (fun i => ⟨PUnit.unit, Fin (q2
                                                                            (q11.run (q17.run (q23.run i)))) × Bool × Fin (q5 (q11.run (q17.run (q23.run i))))⟩) (fun (i : ShelfModel.Sample) => @Prod.mk (Fin (q2 (q11.run (q17.run
                                                                            (q23.run i))))) (Bool × Fin (q5 (q11.run (q17.run (q23.run i))))) (@Fin.mk (q2 (q11.run (q17.run (q23.run i)))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun
                                                                            (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                                            (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q11 (@Reidx.run
                                                                            (@Reidx.stage q1 q11) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q11) q17) q23 i))))) (q24 i)).2)) (q18 (q23.run i))) q86 q109 :);
                                                                            have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 Dot (dot u)) _ q110 :); have q114 := (fun (q112 : ShelfModel.Sample) => q0 _ (q5
                                                                            (q11.run (q17.run (q23.run q112)))) (q12 (q17.run (q23.run q112))) (q18 (q23.run q112)) (q24 q112) :); have q115 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                                                            (ink {u}) _ _ _ q82 q111) q114 :); (Transfer.doneBase q23.stage _ q115 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q22 q116 :) :);
                                                                            (Transfer.discharge _ _ Pairing _ _ q16 q118 :) :); (Transfer.dischargeProof _ _ _ (id (id reps)) _ q10 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                            (@Transfer.tr_std q1 Type ℕ) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q123 :)
                                                                          exact Transfer.doneClose _ _ q125); clear u; intro capture capture capture u capture); simp

set_option maxHeartbeats 4000000 in
theorem ink_card (r) :
    (HFinset.card (ink r) : ℝˢ) = HFinset.card r := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℕ), ∀ (x4 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), ∀ (x5 : Finset (Bool × Fin x3)), @Eq ℝ (@Nat.cast ℝ _ (@Finset.card
                                                          (Fin capture × Bool × Fin x3) (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x3⟩, capture⟩, x4⟩, x5⟩⟩, u), inj' := ink._proof_6
                                                                                                        ⟨⟨⟨⟨PUnit.unit, x3⟩, capture⟩, x4⟩, x5⟩ } x5))) (Nat.cast (Finset.card x5)) from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           let q11 := GermKit.U.standard Type
                                                           have q20 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (ink r))
                                                           let q54 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)
                                                           have q67 := id reps
                                                           have q76 := fun (q32 : ShelfModel.Stage) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q32)
                                                             (@Transfer.tr_std q32 ℕ 0) :); have q74 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q32 (QN 509700000) q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                             (fixed ℕ) _ repeats _ q33 q35 q34 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q36 :); have q72 := (fun (q38 : Reidx q32)
                                                             (q39 : ∀ (i : ShelfModel.Sample), 0 < q33 (q38.run i)) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bit _ (fun i => Bool)
                                                             (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type Bool) :); have q70 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q38.stage (QN 506000000) q40) =>
                                                             have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q40 (@Transfer.Prog.models_empty q38.stage) q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bank _ (fun i => Fin (q40 i)) q42 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Pairing _ (fun i => Bool × Fin (q40 i)) (@Transfer.Prog.models_empty q38.stage) q46 :);
                                                             have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q47 :); have q69 := (fun (q49 : Reidx q38.stage) (q50 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q40
                                                             (q49.run i)))) (q51 : Rep q49.stage r q50) => have q53 := (fun (q52 : ShelfModel.Sample) => q39 (q49.run q52) :); have q55 := (@Transfer.Prog.models_assumeProof q49.stage
                                                             ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q54 (id reps) (fun i => ⟨⟨PUnit.unit, q40 (q49.run i)⟩, q33 (q38.run (q49.run i))⟩) q53
                                                             (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q40 q41 q49))
                                                             (@Rep.reidx _ _ _ _ _ (@Rep.reidx q32 _ _ _ q33 q34 q38) q49)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ r _ q50 q55 q51 :);
                                                             have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q33 (q38.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx
                                                             (Rep.reidx q34 q38) q49) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Block _
                                                             (fun i => Fin (q33 (q38.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bit _ (fun i => Bool)
                                                             (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std q49.stage Type Bool) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bank _ (fun i => Fin (q40
                                                             (q49.run i))) q60 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q49.stage)
                                                             (@Rep.reidx _ _ _ _ q40 q41 q49))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type) q11 _ Pairing _ (fun i => Bool × Fin (q40 (q49.run i))) q59 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :);
                                                             have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Dot _ (fun i => Fin (q33 (q38.run (q49.run i))) × Bool × Fin (q40 (q49.run i)))
                                                             (@Transfer.Prog.models_empty q49.stage) q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q65 :); have q68 := (@Transfer.Prog.fits q49.stage
                                                             ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
                                                             (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2)
                                                             (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2)
                                                             (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                                             @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                             Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
                                                             (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun
                                                             (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q54 q67) r) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q40 (q49.run i)⟩, q33
                                                             (q38.run (q49.run i))⟩, q39 (q49.run i)⟩, q50 i⟩) q56 q66 :); (Transfer.doneBase q49.stage _ q68 :) :); (Transfer.discharge _ _ Reads _ _ q48 q69 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38.stage Type ℕ) q70 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q37 q72 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℕ) q74 :)
                                                           have q85 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card r)
                                                           have q102 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                             (@Transfer.tr_std q1 ℕ 0) :); have q100 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                             (fixed ℕ) _ repeats _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q98 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1
                                                             (QN 506000000) q4) => have q96 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 < q2 (q9.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bit _
                                                             (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bank _ (fun i =>
                                                             Fin (q4 (q9.run i))) q12 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
                                                             (@Rep.reidx q1 _ _ _ q4 q5 q9))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                                                             Type) q11 _ Pairing _ (fun i => Bool × Fin (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Finset ρ.2) _ _ q15 :); have q95 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q4 (q9.run (q17.run i))))) (q19 : Rep q17.stage r q18) =>
                                                             have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q9.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                                                             (Rep.reidx q3 q9) q17) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Block _
                                                             (fun i => Fin (q2 (q9.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bit _ (fun i => Bool)
                                                             (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q9.run
                                                             (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q9) q17) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :);
                                                             have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Bank _ (fun i => Fin (q4 (q9.run (q17.run i)))) q24 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Pairing _ (fun i => Bool × Fin (q4 (q9.run (q17.run i)))) q23 q28 :);
                                                             have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Dot _ (fun i => Fin (q2 (q9.run
                                                             (q17.run i))) × Bool × Fin (q4 (q9.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q30 :); have q78 := (fun (q77 : ShelfModel.Sample) => q10 (q17.run q77) :);
                                                             have q79 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q54 q67 (fun i => ⟨⟨PUnit.unit, q4 (q9.run (q17.run i))⟩, q2 (q9.run
                                                             (q17.run i))⟩) q78 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                                                             (Rep.reidx q5 q9) q17)) (Rep.reidx (Rep.reidx q3 q9) q17)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ r _ q18 q79 q19 :);
                                                             have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q80 :); have q82 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                             Finset ρ.2) (HFinset Dot) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty Dot) (ink r) (fun i => ⟨PUnit.unit, Fin (q2 (q9.run (q17.run i))) × Bool × Fin (q4
                                                             (q9.run (q17.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.map (Bool × Fin (q4 (q9.run (q17.run i)))) (Fin (q2 (q9.run (q17.run i))) × Bool × Fin (q4 (q9.run (q17.run i))))
                                                             (@Function.Embedding.mk (Bool × Fin (q4 (q9.run (q17.run i)))) (Fin (q2 (q9.run (q17.run i))) × Bool × Fin (q4 (q9.run (q17.run i)))) (fun (u : Bool × Fin (q4 (q9.run
                                                             (q17.run i)))) => @Prod.mk (Fin (q2 (q9.run (q17.run i)))) (Bool × Fin (q4 (q9.run (q17.run i)))) (@Fin.mk (q2 (q9.run (q17.run i))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                             (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype
                                                             (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
                                                             fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                             (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                                             Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q9
                                                             (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q17 i))) (q18 i)).1.1.2)
                                                             (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                             (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                             Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
                                                             (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk
                                                             (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4
                                                             (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q17 i)))
                                                             (q18 i)).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q18 i)) q31 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Dot (ink r)) _ q82 :);
                                                             have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (ink r)) _ (fun (i : ShelfModel.Sample) => @Finset.card (Fin (q2 (q9.run (q17.run i))) × Bool × Fin
                                                             (q4 (q9.run (q17.run i)))) (@Finset.map (Bool × Fin (q4 (q9.run (q17.run i)))) (Fin (q2 (q9.run (q17.run i))) × Bool × Fin (q4 (q9.run (q17.run i)))) (@Function.Embedding.mk
                                                             (Bool × Fin (q4 (q9.run (q17.run i)))) (Fin (q2 (q9.run (q17.run i))) × Bool × Fin (q4 (q9.run (q17.run i)))) (fun (u : Bool × Fin (q4 (q9.run (q17.run i)))) => @Prod.mk (Fin (q2
                                                             (q9.run (q17.run i)))) (Bool × Fin (q4 (q9.run (q17.run i)))) (@Fin.mk (q2 (q9.run (q17.run i))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
                                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2)
                                                             (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat
                                                             (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
                                                             fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                             Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2)))
                                                             (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                             (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat)
                                                             (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q2 (@Reidx.run q1 q9 (@Reidx.run
                                                             (@Reidx.stage q1 q9) q17 i)))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q17 i))) (q18 i)).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                                             Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma
                                                             (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
                                                             (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                                             (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                                             Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
                                                             (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q9
                                                             (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q17 i)))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q17 i))) (q18 i)).1.2).2)) u)
                                                             (fun x x_1 e => congrArg Prod.snd e)) (q18 i))) (@Transfer.Prog.models_empty q17.stage) q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Pairing _ (fun i =>
                                                             Bool × Fin (q4 (q9.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q28 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
                                                             (HFinset Pairing) _ r _ q18 q86 q19 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Pairing r) _ q87 :); have q89 := (Transfer.Prog.models_push _
                                                             (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card r) _ (fun i => Finset.card (q18 i)) (@Transfer.Prog.models_empty q17.stage) q88 :); have q90 := (Transfer.tr_eq _ _ (hnatCast (HFinset.card
                                                             (ink r))) (hnatCast (HFinset.card r)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q84) (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q89) :); have q93 := (fun
                                                             (q91 : ShelfModel.Sample) => q0 _ (q4 (q9.run (q17.run q91))) (q10 (q17.run q91)) (q18 q91) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q90 q93) :) :);
                                                             (Transfer.discharge _ _ Reads _ _ q16 q95 :) :); (Transfer.dischargeProof _ _ _ (id (id reps)) _ q8 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                             (@Transfer.tr_std q1 Type ℕ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q100 :)
                                                           exact Transfer.doneClose _ _ q102); clear r; intro capture capture capture r); simp
set_option maxHeartbeats 4000000 in
theorem reads_bound (r : Reads) :
    (HFinset.card r : ℝˢ) ≤ 2 * N := by
  (suffices q0 : ∀ (capture : ℕ) (r : Finset (Bool × Fin capture)), Nat.cast (Finset.card r) ≤ HMul.hMul (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card r)
      have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q24 := @instMulHy._proof_1 ℝ Real.instMul 2 (hnatCast N)
      have q37 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q35 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q9 :); have q34 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q11.run i)))) (q13 : Rep q11.stage r q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type Bool) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _
        (fun i => Fin (q2 (q11.run i))) q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 _ _ _ q2 q3 q11))) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ r _ q12 q18 q13 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 Pairing r) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card r) _ (fun i => Finset.card (q12 i)) (@Transfer.Prog.models_empty q11.stage) q20 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card r)) _ (fun i => Nat.cast (Finset.card (q12 i))) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q21) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 2)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ N _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast N) _ (fun i => Nat.cast (q2 (q11.run i))) q25 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (2 * hnatCast N) _ (fun i =>
        Nat.cast 2 * Nat.cast (q2 (q11.run i))) q22 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q28) :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q2
        (q11.run q31)) (q12 q31) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.discharge _ _ Reads _ _ q10 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
      exact Transfer.doneClose _ _ q37); clear r; intro capture r); simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ r)

variable {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Launch under a located cube; menu keys aren't needed for construction. -/
structure Stock (T : NSA.Obj.{0}) [HFinite T] [Testable T] [Nonempty T] (pos : 0 < V.dim) where
  pool : HFinset Dot → (room T pos).Ray
  legal_pool : Legal pool
  perm (p : HPerm Dot) (S) :
    ∃ g, (pool (himage p S)).pull g ≈ᵣ[rich G] pool S
  none : pool ∅ = 0
  skew {a b c d} (h : Rect a b c d) :
    Thin (rich G) (pool a) (pool b) (pool c) (pool d)
  hot (u) : ¬ (pool {u}).energy ≺ₐ[price G] 1
  rise (s) : (pool s).energy.val ^ 2
    ≼ₐ[locPrice.v] ((HFinset.card s : ℝˢ) + 1)^3
  soot (s) {i : ℕ} (l : 100 ≤ i) (h : i ≤ 509999900)
      (k : (QS i).Mod (HFinset.card s)) :
    smoke (pool s) (Q (i+2)) ≺ₐ[G.res (Q i)] 1


set_option maxHeartbeats 4000000 in
theorem ink_rect {a b c d : Reads} (h : Rect a b c d) :
    Rect (ink a) (ink b) (ink c) (ink d) := by
  unfold Rect at *
  (suffices q0 : ∀ (capture : ℕ), ∀ {x7 : Finset (Bool × Fin capture)}, ∀ {x8 : Finset (Bool × Fin capture)}, ∀ {x9 : Finset (Bool × Fin capture)}, ∀ {x10 : Finset (Bool × Fin capture)}, (∀ (i : Bool × Fin capture), (i ∈ x7 ↔ i ∈ x8) ∧ (i ∈ x9 ↔ i ∈ x10) ∨ (i ∈ x7 ↔ i ∈ x10) ∧ (i ∈ x9 ↔ i ∈ x8)) → ∀ (x12 : ℕ), ∀ (x13 : @LT.lt ℕ _
     (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x12), ∀ (i : Fin x12 × Bool × Fin capture), @Or (@And (@Iff (@Membership.mem (Fin x12 × Bool × Fin capture) (Finset (Fin x12 × Bool × Fin capture)) _
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x7⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x7⟩ } x7) i) (@Membership.mem (Fin x12 × Bool × Fin capture) (Finset
     (Fin x12 × Bool × Fin capture)) _ (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x8⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x8⟩ } x8) i)) (@Iff (@Membership.mem
     (Fin x12 × Bool × Fin capture) (Finset (Fin x12 × Bool × Fin capture)) _
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x9⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x9⟩ } x9) i) (@Membership.mem (Fin x12 × Bool × Fin capture) (Finset
     (Fin x12 × Bool × Fin capture)) _ (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x10⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x10⟩ } x10) i))) (@And (@Iff
     (@Membership.mem (Fin x12 × Bool × Fin capture) (Finset (Fin x12 × Bool × Fin capture)) _
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x7⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x7⟩ } x7) i) (@Membership.mem (Fin x12 × Bool × Fin capture) (Finset
     (Fin x12 × Bool × Fin capture)) _ (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x10⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x10⟩ } x10) i)) (@Iff (@Membership.mem
     (Fin x12 × Bool × Fin capture) (Finset (Fin x12 × Bool × Fin capture)) _
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x9⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x9⟩ } x9) i) (@Membership.mem (Fin x12 × Bool × Fin capture) (Finset
     (Fin x12 × Bool × Fin capture)) _ (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x8⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, capture⟩, x12⟩, x13⟩, x8⟩ } x8) i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN 506000000
      let q5 := GermKit.U.standard Type
      let q77 := QN 509700000
      let q128 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q77
      let q141 := HFinset Dot
      have q142 := id reps
      have q151 := fun (q106 : ShelfModel.Stage) => have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q106) (@Transfer.tr_std q106 ℕ 0) :); have q149 := (fun
        (q107 : ShelfModel.Sample → ℕ) (q108 : Rep q106 q77 q107) => have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q107 q109 q108 :); have q111 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q110 :); have q147 := (fun (q112 : Reidx q106) (q113 : ∀ (i : ShelfModel.Sample), 0 < q107 (q112.run i)) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q112.stage) (@Transfer.tr_std q112.stage Type Bool) :); have q145 := (fun (q114 : ShelfModel.Sample → ℕ) (q115 : Rep q112.stage q4 q114) => have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ N _ q114 (@Transfer.Prog.models_empty q112.stage) q115 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin
        (q114 i)) q116 q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q114 i))
        (@Transfer.Prog.models_empty q112.stage) q120 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q121 :); have q144 := (fun (q123 : Reidx q112.stage) (q124 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q114
        (q123.run i)))) (q125 : Rep q123.stage a q124) => have q127 := (fun (q126 : ShelfModel.Sample) => q113 (q123.run q126) :); have q129 := (@Transfer.Prog.models_assumeProof q123.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
        0 < ρ.2) _ q128 (id reps) (fun i => ⟨⟨PUnit.unit, q114 (q123.run i)⟩, q107 (q112.run (q123.run i))⟩) q127 (@Transfer.Prog.models_push _ _ _ _ _ q77 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q4 q114 q115 q123)) (@Rep.reidx _ _ _ q77 _ (@Rep.reidx q106 _ _ q77 q107 q108 q112) q123)) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads _ a _ q124 q129 q125 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q107 (q112.run (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx
        (Rep.reidx q108 q112) q123) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Block _ (fun i => Fin (q107 (q112.run (q123.run i))))
        (@Transfer.Prog.models_empty q123.stage) q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q123.stage) (@Transfer.tr_std q123.stage Type Bool) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q114 (q123.run i))) q134 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q123.stage) (@Rep.reidx _ _ _ q4 q114 q115 q123))) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Pairing _ (fun i => Bool × Fin (q114 (q123.run i))) q133 q136 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Dot _
        (fun i => Fin (q107 (q112.run (q123.run i))) × Bool × Fin (q114 (q123.run i))) (@Transfer.Prog.models_empty q123.stage) q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q139 :);
        have q143 := (@Transfer.Prog.fits q123.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk
        (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
        (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q128 q142) a) q141 (fun i => ⟨⟨⟨⟨PUnit.unit, q114 (q123.run i)⟩, q107 (q112.run (q123.run i))⟩, q113 (q123.run i)⟩, q124 i⟩) q130 q140 :);
        (Transfer.doneBase q123.stage _ q143 :) :); (Transfer.discharge _ _ Reads _ _ q122 q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112.stage Type ℕ) q145 :) :); (Transfer.dischargeProof _ _ _
        (id reps) _ q111 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type ℕ) q149 :)
      have q204 := fun (q163 : ShelfModel.Stage) => have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q163) (@Transfer.tr_std q163 ℕ 0) :); have q202 := (fun
        (q164 : ShelfModel.Sample → ℕ) (q165 : Rep q163 q77 q164) => have q167 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q164 q166 q165 :); have q168 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q167 :); have q201 := (fun (q169 : Reidx q163) (q170 : ∀ (i : ShelfModel.Sample), 0 < q164 (q169.run i)) => have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q169.stage) (@Transfer.tr_std q169.stage Type Bool) :); have q199 := (fun (q171 : ShelfModel.Sample → ℕ) (q172 : Rep q169.stage q4 q171) => have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ N _ q171 (@Transfer.Prog.models_empty q169.stage) q172 :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin
        (q171 i)) q173 q175 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q171 i))
        (@Transfer.Prog.models_empty q169.stage) q177 :); have q179 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q178 :); have q198 := (fun (q180 : Reidx q169.stage) (q181 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q171
        (q180.run i)))) (q182 : Rep q180.stage b q181) => have q184 := (fun (q183 : ShelfModel.Sample) => q170 (q180.run q183) :); have q185 := (@Transfer.Prog.models_assumeProof q180.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
        0 < ρ.2) _ q128 q142 (fun i => ⟨⟨PUnit.unit, q171 (q180.run i)⟩, q164 (q169.run (q180.run i))⟩) q184 (@Transfer.Prog.models_push _ _ _ _ _ q77 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q4 q171 q172 q180)) (@Rep.reidx _ _ _ q77 _ (@Rep.reidx q163 _ _ q77 q164 q165 q169) q180)) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads _ b _ q181 q185 q182 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q164 (q169.run (q180.run i))) (@Transfer.Prog.models_empty q180.stage) (Rep.reidx
        (Rep.reidx q165 q169) q180) :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Block _ (fun i => Fin (q164 (q169.run (q180.run i))))
        (@Transfer.Prog.models_empty q180.stage) q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q180.stage) (@Transfer.tr_std q180.stage Type Bool) :);
        have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q171 (q180.run i))) q190 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q180.stage) (@Rep.reidx _ _ _ q4 q171 q172 q180))) :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Pairing _ (fun i => Bool × Fin (q171 (q180.run i))) q189 q192 :); have q194 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Dot _
        (fun i => Fin (q164 (q169.run (q180.run i))) × Bool × Fin (q171 (q180.run i))) (@Transfer.Prog.models_empty q180.stage) q194 :); have q196 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q195 :);
        have q197 := (@Transfer.Prog.fits q180.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk
        (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
        (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q128 q142) b) q141 (fun i => ⟨⟨⟨⟨PUnit.unit, q171 (q180.run i)⟩, q164 (q169.run (q180.run i))⟩, q170 (q180.run i)⟩, q181 i⟩) q186 q196 :);
        (Transfer.doneBase q180.stage _ q197 :) :); (Transfer.discharge _ _ Reads _ _ q179 q198 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q169.stage Type ℕ) q199 :) :);
        (Transfer.dischargeProof _ _ _ q142 _ q168 q201 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q163 Type ℕ) q202 :)
      have q252 := fun (q211 : ShelfModel.Stage) => have q214 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q211) (@Transfer.tr_std q211 ℕ 0) :); have q250 := (fun
        (q212 : ShelfModel.Sample → ℕ) (q213 : Rep q211 q77 q212) => have q215 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q212 q214 q213 :); have q216 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q215 :); have q249 := (fun (q217 : Reidx q211) (q218 : ∀ (i : ShelfModel.Sample), 0 < q212 (q217.run i)) => have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q217.stage) (@Transfer.tr_std q217.stage Type Bool) :); have q247 := (fun (q219 : ShelfModel.Sample → ℕ) (q220 : Rep q217.stage q4 q219) => have q222 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ N _ q219 (@Transfer.Prog.models_empty q217.stage) q220 :); have q223 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin
        (q219 i)) q221 q223 :); have q225 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q219 i))
        (@Transfer.Prog.models_empty q217.stage) q225 :); have q227 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q226 :); have q246 := (fun (q228 : Reidx q217.stage) (q229 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q219
        (q228.run i)))) (q230 : Rep q228.stage c q229) => have q232 := (fun (q231 : ShelfModel.Sample) => q218 (q228.run q231) :); have q233 := (@Transfer.Prog.models_assumeProof q228.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
        0 < ρ.2) _ q128 q142 (fun i => ⟨⟨PUnit.unit, q219 (q228.run i)⟩, q212 (q217.run (q228.run i))⟩) q232 (@Transfer.Prog.models_push _ _ _ _ _ q77 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q4 q219 q220 q228)) (@Rep.reidx _ _ _ q77 _ (@Rep.reidx q211 _ _ q77 q212 q213 q217) q228)) :); have q234 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads _ c _ q229 q233 q230 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q212 (q217.run (q228.run i))) (@Transfer.Prog.models_empty q228.stage) (Rep.reidx
        (Rep.reidx q213 q217) q228) :); have q236 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Block _ (fun i => Fin (q212 (q217.run (q228.run i))))
        (@Transfer.Prog.models_empty q228.stage) q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q228.stage) (@Transfer.tr_std q228.stage Type Bool) :);
        have q239 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q219 (q228.run i))) q238 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q228.stage) (@Rep.reidx _ _ _ q4 q219 q220 q228))) :); have q240 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Pairing _ (fun i => Bool × Fin (q219 (q228.run i))) q237 q240 :); have q242 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Dot _
        (fun i => Fin (q212 (q217.run (q228.run i))) × Bool × Fin (q219 (q228.run i))) (@Transfer.Prog.models_empty q228.stage) q242 :); have q244 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q243 :);
        have q245 := (@Transfer.Prog.fits q228.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk
        (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
        (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q128 q142) c) q141 (fun i => ⟨⟨⟨⟨PUnit.unit, q219 (q228.run i)⟩, q212 (q217.run (q228.run i))⟩, q218 (q228.run i)⟩, q229 i⟩) q234 q244 :);
        (Transfer.doneBase q228.stage _ q245 :) :); (Transfer.discharge _ _ Reads _ _ q227 q246 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q217.stage Type ℕ) q247 :) :);
        (Transfer.dischargeProof _ _ _ q142 _ q216 q249 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 Type ℕ) q250 :)
      have q300 := fun (q259 : ShelfModel.Stage) => have q262 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q259) (@Transfer.tr_std q259 ℕ 0) :); have q298 := (fun
        (q260 : ShelfModel.Sample → ℕ) (q261 : Rep q259 q77 q260) => have q263 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q260 q262 q261 :); have q264 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q263 :); have q297 := (fun (q265 : Reidx q259) (q266 : ∀ (i : ShelfModel.Sample), 0 < q260 (q265.run i)) => have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q265.stage) (@Transfer.tr_std q265.stage Type Bool) :); have q295 := (fun (q267 : ShelfModel.Sample → ℕ) (q268 : Rep q265.stage q4 q267) => have q270 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ N _ q267 (@Transfer.Prog.models_empty q265.stage) q268 :); have q271 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q270 :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin
        (q267 i)) q269 q271 :); have q273 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q272 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q267 i))
        (@Transfer.Prog.models_empty q265.stage) q273 :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q274 :); have q294 := (fun (q276 : Reidx q265.stage) (q277 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q267
        (q276.run i)))) (q278 : Rep q276.stage d q277) => have q280 := (fun (q279 : ShelfModel.Sample) => q266 (q276.run q279) :); have q281 := (@Transfer.Prog.models_assumeProof q276.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
        0 < ρ.2) _ q128 q142 (fun i => ⟨⟨PUnit.unit, q267 (q276.run i)⟩, q260 (q265.run (q276.run i))⟩) q280 (@Transfer.Prog.models_push _ _ _ _ _ q77 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q4 q267 q268 q276)) (@Rep.reidx _ _ _ q77 _ (@Rep.reidx q259 _ _ q77 q260 q261 q265) q276)) :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads _ d _ q277 q281 q278 :); have q283 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q260 (q265.run (q276.run i))) (@Transfer.Prog.models_empty q276.stage) (Rep.reidx
        (Rep.reidx q261 q265) q276) :); have q284 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q283 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Block _ (fun i => Fin (q260 (q265.run (q276.run i))))
        (@Transfer.Prog.models_empty q276.stage) q284 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q276.stage) (@Transfer.tr_std q276.stage Type Bool) :);
        have q287 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q267 (q276.run i))) q286 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q276.stage) (@Rep.reidx _ _ _ q4 q267 q268 q276))) :); have q288 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q287 :); have q289 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Pairing _ (fun i => Bool × Fin (q267 (q276.run i))) q285 q288 :); have q290 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q289 :); have q291 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Dot _
        (fun i => Fin (q260 (q265.run (q276.run i))) × Bool × Fin (q267 (q276.run i))) (@Transfer.Prog.models_empty q276.stage) q290 :); have q292 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q291 :);
        have q293 := (@Transfer.Prog.fits q276.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) × Finset (Bool × Fin ρ.1.1.2)) => @Finset.map (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (@Function.Embedding.mk
        (Bool × Fin ρ.1.1.1.2) (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2) (fun (u : Bool × Fin ρ.1.1.1.2) => @Prod.mk (Fin ρ.1.1.2) (Bool × Fin ρ.1.1.1.2) (@Fin.mk ρ.1.1.2 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit ρ.1.1.2) ρ.1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) ρ.2) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) => Finset (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
        (nat_lit 0) < ρ.2) (OfNat.ofNat (nat_lit 0) < repeats) q128 q142) d) q141 (fun i => ⟨⟨⟨⟨PUnit.unit, q267 (q276.run i)⟩, q260 (q265.run (q276.run i))⟩, q266 (q276.run i)⟩, q277 i⟩) q282 q292 :);
        (Transfer.doneBase q276.stage _ q293 :) :); (Transfer.discharge _ _ Reads _ _ q275 q294 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q265.stage Type ℕ) q295 :) :);
        (Transfer.dischargeProof _ _ _ q142 _ q264 q297 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q259 Type ℕ) q298 :)
      have q324 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q322 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 i)) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :);
        have q321 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q13.run i)))) (q15 : Rep q13.stage a q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q13.run i))) q16 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q13))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Finset ρ.2) _ _ q19 :); have q320 := (fun (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q13.run (q21.run i))))) (q23 : Rep q21.stage b q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage Type Bool) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q13.run (q21.run i)))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q13) q21) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i =>
        Fin (q2 (q13.run (q21.run i)))) q24 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run
        (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q29 :); have q319 := (fun (q31 : Reidx q21.stage) (q32 : (i : ShelfModel.Sample) → Finset (Bool × Fin
        (q2 (q13.run (q21.run (q31.run i)))))) (q33 : Rep q31.stage c q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q31.stage)
        (@Transfer.tr_std q31.stage Type Bool) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q13.run (q21.run (q31.run i))))) q34 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ q4 _ (Rep.reidx (Rep.reidx q3 q13) q21) q31))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q21.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q36 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q37 :); have q318 := (fun (q39 : Reidx q31.stage) (q40 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run i)))))))
        (q41 : Rep q39.stage d q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type Bool) :); have q43 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q13) q21) q31) q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q13.run (q21.run (q31.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q43 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q13.run (q21.run (q31.run (q39.run i)))))) q42 q45 :);
        have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q71 := (fun (q48 : NSA.Obj.El Pairing) (q49 : Reidx q39.stage) (q50 : (i : ShelfModel.Sample) → Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run
        (q49.run i))))))) (q51 : Rep q49.stage q48 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std q49.stage Type Bool) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q13.run (q21.run (q31.run (q39.run (q49.run i))))))) q52 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ _ _ q4 _ q43 q49))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q49.run i))))))) (@Transfer.Prog.models_empty q49.stage) q54 :); have q56 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _
        (@Rep.reidx _ _ _ a q14 q15 q21) q31) q39) q49 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ a _ (fun i => q14 (q21.run (q31.run (q39.run (q49.run i))))) q55 q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ q48 _ q50 q57 q51 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset Pairing) _ b _ (fun i => q22 (q31.run (q39.run (q49.run i)))) q55 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q22 q23 q31) q39) q49) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Pairing _ q48 _ q50 q60 q51 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ c _ (fun i => q32 (q39.run
        (q49.run i))) q55 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q32 q33 q39) q49) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Pairing _ q48 _ q50 q63 q51 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ d _ (fun i => q40 (q49.run i)) q55 (@Rep.reidx _ _ _ d q40 q41 q49) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Pairing _ q48 _ q50 q66 q51 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q67 :); have q69 := (Transfer.tr_and _ _ _ _ (Transfer.tr_iff _ _ _ _ q59 q62) (Transfer.tr_iff _ _ _ _ q65 q68) :);
        (Transfer.tr_or _ _ _ _ q69 (@Transfer.tr_and _ _ _ _ _ (@Transfer.tr_iff _ _ _ _ _ q59 q68) (@Transfer.tr_iff _ _ _ _ _ q65 q62)) :) :); have q72 := (@Transfer.tr_all q39.stage Pairing (fun i => Bool × Fin (q2 (q13.run (q21.run
        (q31.run (q39.run i)))))) (fun i => (i ∈ a ↔ i ∈ b) ∧ (i ∈ c ↔ i ∈ d) ∨ (i ∈ a ↔ i ∈ d) ∧ (i ∈ c ↔ i ∈ b)) (fun i i_1 => (i_1 ∈ q14 (q21.run (q31.run (q39.run i))) ↔ i_1 ∈ q22 (q31.run (q39.run i))) ∧ (i_1 ∈ q32
        (q39.run i) ↔ i_1 ∈ q40 i) ∨ (i_1 ∈ q14 (q21.run (q31.run (q39.run i))) ↔ i_1 ∈ q40 i) ∧ (i_1 ∈ q32 (q39.run i) ↔ i_1 ∈ q22 (q31.run (q39.run i)))) q47 q71 :); have q317 := (fun (q73 : Reidx q39.stage)
        (q74 : ∀ (i : ShelfModel.Sample) (i_1 : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run i))))))), (i_1 ∈ q14 (q21.run (q31.run (q39.run (q73.run i)))) ↔ i_1 ∈ q22 (q31.run (q39.run (q73.run i)))) ∧ (i_1 ∈ q32 (q39.run
        (q73.run i)) ↔ i_1 ∈ q40 (q73.run i)) ∨ (i_1 ∈ q14 (q21.run (q31.run (q39.run (q73.run i)))) ↔ i_1 ∈ q40 (q73.run i)) ∧ (i_1 ∈ q32 (q39.run (q73.run i)) ↔ i_1 ∈ q22 (q31.run (q39.run (q73.run i))))) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std q73.stage ℕ 0) :); have q157 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _
        (@Rep.reidx _ _ _ a q14 q15 q21) q31) q39) q73 :); have q315 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q73.stage q77 q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q75 q78 q76 :);
        have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q79 :); have q313 := (fun (q81 : Reidx q73.stage) (q82 : ∀ (i : ShelfModel.Sample), 0 < q75 (q81.run i)) => have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Block _ (fun i => Fin (q75 (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q81.stage)
        (@Rep.reidx _ _ _ q77 q75 q76 q81))) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q81.stage) (@Transfer.tr_std q81.stage Type Bool) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ q4 _
        (@Rep.reidx _ _ _ q4 _ q43 q73) q81) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run i)))))))) q84 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run
        (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) q83 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q205 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b q22 q23 q31) q39) q73) q81 :); have q308 := (fun (q91 : NSA.Obj.El Dot) (q92 : Reidx q81.stage) (q93 : (i : ShelfModel.Sample) → Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run (q92.run i))))))))) (q94 : Rep q92.stage q91 q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q75 (q81.run (q92.run i))) (@Transfer.Prog.models_empty q92.stage)
        (Rep.reidx (Rep.reidx q76 q81) q92) :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Block _ (fun i => Fin (q75 (q81.run (q92.run i))))
        (@Transfer.Prog.models_empty q92.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q92.stage) (@Transfer.tr_std q92.stage Type Bool) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i)))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ _ _ q4 _
        (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ q43 q73) q81) q92) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bank _ (fun i => Fin (q2
        (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) q98 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Pairing _ (fun i => Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) q97 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q103 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Dot _ (fun i => Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i)))))))))
        (@Transfer.Prog.models_empty q92.stage) q104 :); have q153 := (fun (q152 : ShelfModel.Sample) => q82 (q92.run q152) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run (q92.run i)))))))) (@Transfer.Prog.models_empty q92.stage) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ q43 q73) q81) q92) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q77 _ (fun i => q75 (q81.run (q92.run i))) q154 (Rep.reidx (Rep.reidx q76 q81) q92) :); have q156 := (@Transfer.Prog.models_assumeProof q92.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ q128 q142 (fun i =>
        ⟨⟨PUnit.unit, q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i)))))))⟩, q75 (q81.run (q92.run i))⟩) q153 q155 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ a _
        (fun i => q14 (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))) q156 (Rep.reidx (Rep.reidx q157 q81) q92) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q151) _ q158 :);
        have q160 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q141 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Dot) (ink a) (fun i => ⟨PUnit.unit, Fin (q75 (q81.run
        (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))) => @Prod.mk (Fin (q75 (q81.run (q92.run i)))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Fin.mk (q75 (q81.run (q92.run i))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q14 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q14 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))))))).1.2).2)) u) (fun x x_1 e =>
        congrArg Prod.snd e)) (q14 (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i)))))))) q105 q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Dot _ q91 _ q93 q160 q94 :);
        have q162 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q161 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ b _ (fun i => q22 (q31.run (q39.run (q73.run (q81.run
        (q92.run i)))))) q156 (Rep.reidx q205 q92) :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q204) _ q206 :); have q208 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) q141 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Dot) (ink b) (fun i => ⟨PUnit.unit, Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run (q92.run i))))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run
        (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) => @Prod.mk (Fin (q75 (q81.run (q92.run i)))) (Bool × Fin (q2 (q13.run
        (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Fin.mk (q75 (q81.run (q92.run i))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))).1.2).2)) u) (fun x x_1 e =>
        congrArg Prod.snd e)) (q22 (q31.run (q39.run (q73.run (q81.run (q92.run i))))))) q105 q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Dot _ q91 _ q93 q208 q94 :); have q210 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q209 :); have q253 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q32 q33 q39) q73) q81) q92 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads _ c _ (fun i => q32 (q39.run (q73.run (q81.run (q92.run i))))) q156 q253 :); have q255 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q252) _ q254 :);
        have q256 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q141 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Dot) (ink c) (fun i => ⟨PUnit.unit, Fin (q75 (q81.run
        (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))) => @Prod.mk (Fin (q75 (q81.run (q92.run i)))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Fin.mk (q75 (q81.run (q92.run i))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q32 (q39.run (q73.run (q81.run (q92.run i)))))) q105 q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Dot _ q91 _ q93 q256 q94 :); have q258 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q257 :); have q301 := (Transfer.Prog.models_push _ (fun ρ => Finset (Bool × Fin ρ.1.1.2)) Reads _ d _ (fun i => q40 (q73.run
        (q81.run (q92.run i)))) q156 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q40 q41 q73) q81) q92) :); have q302 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q300) _ q301 :);
        have q303 := (@Transfer.Prog.models_push q92.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q141 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty Dot) (ink d) (fun i => ⟨PUnit.unit, Fin (q75 (q81.run
        (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run (q92.run i))))))))) (Fin (q75 (q81.run (q92.run i))) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run
        (q92.run i))))))))) => @Prod.mk (Fin (q75 (q81.run (q92.run i)))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run (q92.run i))))))))) (@Fin.mk (q75 (q81.run (q92.run i))) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2)
        (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q40 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i)))) (q82 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))) (q40 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81) q92 i))))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q40 (q73.run (q81.run (q92.run i))))) q105 q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Dot _ q91 _ q93 q303 q94 :); have q305 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q304 :); have q306 := (Transfer.tr_and _ _ _ _ (Transfer.tr_iff _ _ _ _ q162 q210) (Transfer.tr_iff _ _ _ _ q258 q305) :);
        (Transfer.tr_or _ _ _ _ q306 (@Transfer.tr_and _ _ _ _ _ (@Transfer.tr_iff _ _ _ _ _ q162 q305) (@Transfer.tr_iff _ _ _ _ _ q258 q210)) :) :); have q309 := (@Transfer.tr_all q81.stage Dot (fun i => Fin (q75 (q81.run i)) × Bool × Fin
        (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (fun i => (i ∈ ink a ↔ i ∈ ink b) ∧ (i ∈ ink c ↔ i ∈ ink d) ∨ (i ∈ ink a ↔ i ∈ ink d) ∧ (i ∈ ink c ↔ i ∈ ink b)) (fun (i : ShelfModel.Sample) => fun (x85 : Fin (q75
        (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Or (@And (@Iff (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin
        (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75
        (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk (Fin (q75 (q81.run i))) (Bool × Fin
        (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q14 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q14 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q14 (q21.run (q31.run (q39.run (q73.run (q81.run i))))))) x85) (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2
        (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run
        (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run
        (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk
        (Fin (q75 (q81.run i))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk
        (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))).1.2).2)) u) (fun x x_1 e =>
        congrArg Prod.snd e)) (q22 (q31.run (q39.run (q73.run (q81.run i)))))) x85)) (@Iff (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75
        (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2
        (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run
        (q31.run (q39.run (q73.run (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk (Fin (q75 (q81.run i))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run i)))))))) (@Fin.mk (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0)
        (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))).1.2).2)) u) (fun x x_1 e =>
        congrArg Prod.snd e)) (q32 (q39.run (q73.run (q81.run i))))) x85) (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin
        (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk (Fin (q75 (q81.run i))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk
        (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q40 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q40 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q40 (q73.run (q81.run i)))) x85))) (@And (@Iff (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run
        (q31.run (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run
        (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk (Fin
        (q75 (q81.run i))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk
        (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q14 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q14 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q14 (q21.run (q31.run (q39.run (q73.run (q81.run i))))))) x85) (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2
        (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run
        (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run
        (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk
        (Fin (q75 (q81.run i))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk
        (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q40 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))).1.1.2) (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q40 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q40 (q73.run (q81.run i)))) x85)) (@Iff (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin
        (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk (Fin (q75 (q81.run i)))
        (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))))).1.2).2)) u) (fun x x_1 e =>
        congrArg Prod.snd e)) (q32 (q39.run (q73.run (q81.run i))))) x85) (@Membership.mem (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Finset (Fin (q75 (q81.run i)) × Bool × Fin
        (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i))))))))) _ (@Finset.map (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run
        (q39.run (q73.run (q81.run i)))))))) (@Function.Embedding.mk (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (Fin (q75 (q81.run i)) × Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run
        (q81.run i)))))))) (fun (u : Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) => @Prod.mk (Fin (q75 (q81.run i))) (Bool × Fin (q2 (q13.run (q21.run (q31.run (q39.run (q73.run (q81.run i)))))))) (@Fin.mk
        (q75 (q81.run i)) 0 ((@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))).1.1.2) (@Sigma.mk (@Subtype (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q13 (@Reidx.run (@Reidx.stage q1 q13) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))))) (q75 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i))) (q82 i)) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q13) q21) q31 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q13) q21) q31) q39) q73 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q13) q21) q31) q39) q73) q81 i)))))).1.2).2)) u) (fun x x_1 e => congrArg Prod.snd e)) (q22 (q31.run (q39.run (q73.run (q81.run i)))))) x85)))) q90 q308 :); have q311 := (fun (q310 : ShelfModel.Sample) => q0 _ (q74
        (q81.run q310)) _ (q82 q310) :); (Transfer.doneBase q81.stage _ (Transfer.finish _ _ q309 q311) :) :); (Transfer.dischargeProof _ _ _ (id (id reps)) _ q80 q313 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q73.stage Type ℕ) q315 :) :); (Transfer.dischargeProof _ _ _ h _ q72 q317 :) :); (Transfer.discharge _ _ Reads _ _ q38 q318 :) :); (Transfer.discharge _ _ Reads _ _ q30 q319 :) :);
        (Transfer.discharge _ _ Reads _ _ q20 q320 :) :); (Transfer.discharge _ _ Reads _ _ q12 q321 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q322 :)
      exact Transfer.doneClose _ _ q324); clear a b c d h; intro capture a b c d h capture capture)
  rintro ⟨k,x⟩
  specialize h x
  simp; tauto

namespace Stock

variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

def X (r : Reads) := z.pool (ink r)
set_option maxRecDepth 100000 in
theorem legal_X : Legal z.X := by unfold X; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 qi2 qi3
                                                      let q29 := fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat (nat_lit 0) < ρ.2
                                                      let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 509700000)
                                                      let q32 := fun (ρ : Subtype q29) => Finset (Bool × Fin ρ.1.1.2)
                                                      have q45 := id reps
                                                      have q50 := fun (q47 : Sigma q32) => have q48 := (@Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) q29 q47.fst :);
                                                        (@Subtype.property ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (⟨⟨PUnit.unit, q47.fst.val.snd⟩, q48⟩) :)
                                                      have q58 := fun (q51 : Sigma q32) (q52 : Bool × Fin q51.fst.val.fst.snd) (q53 : Bool × Fin q51.fst.val.fst.snd) => have q55 := (@Subtype.property
                                                        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) q29 q51.fst :); have q56 := (@Subtype.property ((_ : PUnit.{1}) × ℕ) (fun ρ => 0 < ρ.2) (⟨⟨PUnit.unit, q51.fst.val.snd⟩, q55⟩) :); fun (q54 : Eq
                                                        (α := Fin (q51.fst (β := q32).val (p := q29).snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) × Bool × Fin (q51.fst (β := q32).val (p := q29).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                        ℕ).snd (β := fun (x : PUnit.{1}) => ℕ))) ((fun (u : Bool × Fin (q51.fst (β := q32).val (p := q29).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ))) =>
                                                        (⟨OfNat.ofNat (nat_lit 0), q56⟩, u)) q52) ((fun (u : Bool × Fin (q51.fst (β := q32).val (p := q29).fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) =>
                                                        ℕ))) => (⟨OfNat.ofNat (nat_lit 0), q56⟩, u)) q53)) => @congrArg _ (Bool × Fin q51.fst.val.fst.snd) _ _ Prod.snd q54
                                                      have q68 := NSA.instAllLegalEl (fixed (Option (Subtype q29)))
                                                      exact fun (q1 : Probe) => have q72 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Reads) (q5 : Plot q4) => have q67 := (fun
                                                        (q6 : NSA.Obj.El q2.obj) => have q66 := (fun (q7 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
                                                        (@Transfer.Prog.models_empty q7) (@Transfer.tr_std q7 ℕ 0) :); have q64 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q7 (QN 509700000) q8) => have q11 := (Transfer.Prog.models_push _
                                                        (fun ρ => ℕ) (fixed ℕ) _ repeats _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q62 := (fun (q13 : Reidx q7)
                                                        (q14 : ∀ (i : ShelfModel.Sample), 0 < q8 (q13.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool)
                                                        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std q13.stage Type Bool) :); have q60 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage (QN 506000000) q15) =>
                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q15 (@Transfer.Prog.models_empty q13.stage) q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                        Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q15 i)) q17 q19 :);
                                                        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i =>
                                                        Bool × Fin (q15 i)) (@Transfer.Prog.models_empty q13.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q22 :);
                                                        have q59 : (∀ (q24 : Reidx q13.stage) (q25 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q15 (q24.run i)))), Rep q24.stage
                                                          (q4 q6) q25 → Transfer.Need q24.stage ShelfModel.Stage.first (Transfer.Prog.Fits (Sigma q32) (fun ρ => Finset (Fin ρ.fst.val.snd × Bool × Fin ρ.fst.val.fst.snd)) (fun ρ =>
                                                          Finset.map { toFun := fun u => (⟨0, q50 ρ⟩, u), inj' := fun x x_1 e => q58 ρ x x_1 e } ρ.snd) (Transfer.Prog.push (Subtype q29) q32 Reads (Transfer.Prog.assumeProof
                                                          ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) q29 (0 < repeats) q30 q45) (q4 q6)) (HFinset Dot))) := (fun (q24 : Reidx q13.stage) (q25 : (i : ShelfModel.Sample) → Finset (Bool × Fin (q15
                                                        (q24.run i)))) (q26 : Rep q24.stage (q4 q6) q25) => have q28 := (fun (q27 : ShelfModel.Sample) => q14 (q24.run q27) :); have q31 := (@Transfer.Prog.models_assumeProof q24.stage
                                                        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) q29 _ q30 (id reps) (fun i => ⟨⟨PUnit.unit, (fun i => q15 (q24.run i)) i⟩, (fun i => (fun i => q8 (q13.run i)) (q24.run i)) i⟩) q28
                                                        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q15 q16 q24))
                                                        (@Rep.reidx _ _ _ _ _ (@Rep.reidx q7 _ _ _ q8 q9 q13) q24)) :); have q33 := (Transfer.Prog.models_push _ q32 Reads _ (q4 q6) _ q25 q31 q26 :); let q34 := (fun i => (fun i => q8
                                                        (q13.run i)) (q24.run i) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q34 (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
                                                        (Rep.reidx q9 q13) q24) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                        (GermKit.U.standard Type) _ Block _ (fun i => Fin ((fun i => (fun i => q8 (q13.run i)) (q24.run i)) i)) (@Transfer.Prog.models_empty q24.stage) q36 :);
                                                        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q24.stage)
                                                        (@Transfer.tr_std q24.stage Type Bool) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin ((fun i => q15 (q24.run i)) i)) q38
                                                        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ q15 q16 q24))) :);
                                                        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i =>
                                                        Bool × Fin ((fun i => q15 (q24.run i)) i)) q37 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Type) (GermKit.U.standard Type) _ Dot _ (fun i => Fin ((fun i => (fun i => q8 (q13.run i)) (q24.run i)) i) × Bool × Fin ((fun i => q15 (q24.run i)) i))
                                                        (@Transfer.Prog.models_empty q24.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q43 :); have q46 := (@Transfer.Prog.fits q24.stage (Sigma q32)
                                                        (fun ρ => Finset (Fin ρ.1.1.2 × Bool × Fin ρ.1.1.1.2)) (fun ρ =>
                                                        Finset.map { toFun := fun u => (⟨0, first._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.1.2⟩⟩, u), inj' := fun x x_1 e => congrArg Prod.snd e } ρ.2) (Transfer.Prog.push (Subtype q29) q32 Reads
                                                        (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) q29 (0 < repeats) q30 q45) (q4 q6)) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, (fun i => q15 (q24.run i)) i⟩, (fun i =>
                                                        (fun i => q8 (q13.run i)) (q24.run i)) i⟩, q28 i⟩, q25 i⟩) q33 q44 :); (Transfer.doneBase q24.stage _ q46 :) :); (Transfer.discharge _ _ Reads _ _ q23 q59 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q60 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q12 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                        (@Transfer.tr_std q7 Type ℕ) q64 :) :); (Transfer.doneClose _ _ q66 :) :); have q69 := (@legal_auto _ _ _ q68 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) q29
                                                        (0 < repeats) q30 OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2) q2 :); have q70 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 (Transfer.Prog.plot_push _ q32 q69 q5) :);
                                                        (@Plot.app _ _ _ _ _ _ _ _ (@legal_pool _ _ _ _ _ qi1 qi2 qi3 pos z q2) (fun i => ink (q4 i)) q70 :) :);
                                                        (@plot_fun q1 (fun i => NSA.Obj.El Reads) (fun i x => Ray (room T pos)) (internalSpace Dyn) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (@Flag.space G κ C)) (fun i =>
                                                           instLawElInternalSpaceDyn Reads) (fun i x => Ray.instLawHomInternalSpaceDynSpace) (fun i r => z.pool (ink r)) q72 :))
@[simp] theorem empty : z.X ∅ = 0 := by rw [X,ink_empty,z.none]

theorem thin {a b c d} (h : Rect a b c d) :
    Thin (rich G) (z.X a) (z.X b) (z.X c) (z.X d) :=
  z.skew (ink_rect h)

theorem growth (r) : (z.X r).energy.val ^ 2
    ≼ₐ[locPrice.v] ((HFinset.card r : ℝˢ) + 1)^3 := by
  simpa only [ink_card,X] using z.rise (ink r)

theorem smoke_spark (r) : smoke (z.X r) spark ≺ₐ[ruby G] 1 :=
  z.soot _ (i:=509300000) (by decide) (by decide) (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Hy ℝ) := hnatCast (HFinset.card (ink r))
                                                       have q3 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509300000 rfl
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Q 506000000
                                                       let q7 := Tropic.Step.one q5
                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 509300000) q7) (@Iff.refl _) (Q_gap q3)
                                                       let q9 := Scale.v (QS 509300000)
                                                       have q10 := Tropic.Step.cmp_link q5 q9 (Q 509300000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                       let q11 := Tropic.Step.cost q5 q6
                                                       let q12 : (Hy ℝ) := hnatCast (HFinset.card r)
                                                       have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q14 : (Hy ℝ) := 2 * hnatCast N
                                                       let q15 := Tropic.Op.sub q5 q12 q14
                                                       let q16 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3
                                                                                          (fun h => q6) fun h => Q 509300000))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q2 q12) (Tropic.fork q5 6 (fun h => q12) fun h =>
                                                         q14)) (Tropic.fork q5 8 (fun h => hnatCast N) (Tropic.fork q5 9 (fun h => q15) fun h => Tropic.Op.sub q5 (hnatCast N) q6))) }
                                                       have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 0 q7 23 rfl rfl)
                                                       let q18 := Tropic.Mag.join q5 q9 q6
                                                       have q19 := Tropic.Mag.rightMark q5 q18 q9 q6 (Tropic.Mag.rootMark q5 q18)
                                                       have q20 := Tropic.Mag.marked q5 q16 q18 q6 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q16 2 q11 23 rfl rfl) q19
                                                       have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q17) _ q20
                                                       have q24 := fun (q22 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.of_zero q5 q6 true q22)
                                                       let q25 := Tropic.Step.two q5
                                                       have q26 := Tropic.Mag.weak q5 q16 q18 q25 q6 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q5 q16 3 q6 23 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 23 2))
                                                         (Tropic.spot_intro q5 q16 2 q11 23 rfl rfl) (Tropic.Step.cost_lb q5 q6) q24 (Tropic.Mag.twoMark q5 q18)
                                                       have q28 := Tropic.spot_intro q5 q16 8 (hnatCast N) 23 rfl rfl
                                                       have q29 := Tropic.Op.scaleMul q5 2 (hnatCast N) q14 1 2 rfl (Tropic.Op.castRow q5 2)
                                                       have q30 := Tropic.Lin.rscale q5 q16 q14 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q5 q16 7 q14 23 rfl rfl) (hnatCast N) (Tropic.Pack.spot (Nat.pow 23 8)) q28 1 2 q29
                                                       have q31 := Tropic.Lin.rzNeg q5 q16 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 23 8)) 2))) q30
                                                       have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 5 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q5 q16 6 q12 23 rfl rfl) q2 _
                                                         (Tropic.spot_intro q5 q16 1 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 q12)) _ q31
                                                       have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 9 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 q14 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 6 q12 23 rfl rfl)
                                                         (Tropic.Op.subRow q5 q12 q14)
                                                       have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzTimes q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 10 _ 23 rfl rfl) q6 _
                                                         (Tropic.spot_intro q5 q16 3 q6 23 rfl rfl) _ _ q28 (@Tropic.Op.subRow q5 _ q6)) 2)
                                                       have q35 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34)
                                                       have q36 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 q2 q12) 23 rfl rfl
                                                       have q37 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q12) (@ink_card r))
                                                       have q38 := Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q36 q37)
                                                       have q39 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 q12 q14) (reads_bound r)
                                                       have q40 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q16 9 q15 23 rfl rfl) q39
                                                       have q43 := Tropic.spot_intro q5 q16 10 (Tropic.Op.sub q5 (hnatCast N) q6) 23 rfl rfl
                                                       have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) (@QN_cast _))
                                                       have q45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q43 q44) 2
                                                       have q55 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) 23 rfl rfl
                                                       have q57 := Tropic.spot_intro q5 q16 4 (Q 509300000) 23 rfl rfl
                                                       have q58 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q18)
                                                       have q59 := Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q5 q16 0 q7 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q58
                                                       have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 23 rfl rfl) _ _ q57 q8 q10 _ q59 (@Tropic.checked q5 q16 _ 23 rfl rfl)
                                                       have q62 := fun (q1 : ¬Scale.Mod (QS 509300000) q2) => have q50 := (fun (q48 : Tropic.Good q5 true true q2) => have q49 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card
                                                         (ink r))) q48 :); (Tropic.Step.cmp_z q5 q9 q2 q7 q1 q49 :) :); have q52 := (fun (q27 : ¬Tropic.Cmp q5 q25 q2 q6) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q5 q16 3 q6 23 rfl rfl) q27 :); have q42 := (Tropic.Lin.times q5 q16 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q41 2 :);
                                                         have q46 := (Tropic.Lin.plus q5 q16 true q2 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) q42 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 10))) 2) q45 :); have q47 := (Tropic.Lin.plus q5 q16 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q40 (Tropic.Pack.plus (Tropic.Pack.times
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)) q46 :); (Tropic.Lin.finish q5 q16 true q2 true
                                                         (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q16 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)
                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q47) 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q50 :) :);
                                                         have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q6 23 rfl rfl) (Classical.byContradiction q52)
                                                         (Tropic.Step.cmp_z q5 q9 q2 q7 q1) (Tropic.Mag.twoMark q5 q18) :); have q54 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q53) :);
                                                         have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 23 rfl rfl) q1 q10 _ q54 q55 :);
                                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q60) :)
                                                       exact Classical.byContradiction q62))

variable [Deep G]

set_option maxHeartbeats 4000000 in
theorem mild (r) : (z.X r).Mild (nGoal G) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 506000000
   let q6 := Scale.R.val (Scale.res G q5)
   let q7 := Scale.R.val (Ray.energy (X z r))
   let q8 := Tropic.Step.one q4
   let q11 := Q 100
   let q12 := Tropic.Step.zero q4
   have q14 := fun (q10 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q12 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q11 true q10)
   have q15 := Tropic.Step.cmp_link q4 (Scale.v locPrice) q11 q8 (@And.right _ _ (@QS_cmp _)) q14
   let q16 := Tropic.Step.cost q4 (Scale.v locPrice)
   let q17 := q5 - q6
   let q18 := q7 ^ 2
   let q19 : (Hy ℝ) := hnatCast (HFinset.card r)
   let q20 := q19 + 1
   let q21 := Tropic.Op.pow q4 q20 2
   let q22 := Tropic.Op.pow q4 q20 1
   let q23 := q20 ^ 3
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 : (Hy ℝ) := hnatCast N
   let q26 := 2 * q25
   let q27 := Tropic.Op.sub q4 q19 q26
   let q28 : (Tropic.Basis q4) := { base := 41, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q16) fun h => q8) (Tropic.fork q4 2 (fun h => Scale.v locPrice) fun h => q7)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => q5) fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 6 (fun h => Q 510000000) (Tropic.fork q4 7 (fun h => q17) fun h => q18)))) (Tropic.fork q4 12 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => q20) fun h => q21) (Tropic.fork q4 11 (fun h => q22) fun h => q23)) (Tropic.fork q4 14 (Tropic.fork q4 13 (fun h => q27) fun h => q11) (Tropic.fork q4 15 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 16
     (fun h => Tropic.Step.cost q4 q6) fun h => q6)))) }
   have q29 := Tropic.X.G.upper _ _ _ (XRTrop.val G (Ray.energy (X z r))) rfl
   let q30 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q6 q11) q5) (Scale.v G)
   have q31 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q30)
   have q33 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 3))))) 41 rfl rfl
   have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl)
   have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q28 5 _ 41 rfl rfl) (@Tropic.Mag.rightMark q4 q30 _ q5 (@Tropic.Mag.leftMark q4 q30 _ _ (Tropic.Mag.rootMark q4 q30)))
   have q37 := @Nat.le_of_ble_eq_true (Nat.succ 100) 506000000 rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q5 q8) (@Iff.refl _) (Q_gap q37)
   have q39 := Tropic.spot_intro q4 q28 5 (Tropic.Step.cost q4 q5) 41 rfl rfl
   let q40 := Tropic.Step.two q4
   have q41 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q4 q30)
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q35) _ (Tropic.Mag.plus _ _ _ _ q36 _ q41)
   have q43 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))))) 41 rfl rfl
   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q38 q15 _ q42 q43
   have q45 := Tropic.spot_intro q4 q28 6 (Q 510000000) 41 rfl rfl
   have q46 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 510000000 rfl
   have q47 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q8) (@Iff.refl _) (Q_gap q46)
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) (@tall _ qi4) (Tropic.Step.cmp_z _ _ _ _ q47) q31
   have q49 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 6))))) 41 rfl rfl
   have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ q45 q47 q15 _ q48 q49
   let q53 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q6 q5) (Scale.v G)
   have q54 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q53)
   have q58 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q53 _ _ (Tropic.Mag.rootMark q4 q53))
   have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q39 q58) _ (@Tropic.Mag.weak q4 q28 q53 q40 q5 _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q38)
     (@Tropic.Mag.twoMark q4 q53))
   have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q35) _ q59
   have q70 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q4 q20)
   let q71 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
   let q72 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q73 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q71 q72
   have q74 := Tropic.X.NF.add _ q19 q8 q20 _ _ _ (@Eq.refl (Hy ℝ) q20) (Tropic.X.NF.atom q4 q19) (Tropic.X.NF.one q4) q73
   have q75 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
   have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
   have q79 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q72 q71
   let q80 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q72 q71
   have q81 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q4) q72 q71 q72 q72 q71 q80 q76 q78 q79
   have q82 := Tropic.X.NF.scale q4 q20 q22 q80 q80 0 1 0 0 (@Eq.refl Bool true) q70 q74 q81
   have q92 := Tropic.spot_intro q4 q28 15 (Tropic.Step.cost q4 q11) 41 rfl rfl
   let q93 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q40 q6) q11
   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q93)
   have q95 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 14 q11 41 rfl rfl) _ _ q92 (Tropic.Step.cost_lb q4 q11) q14 (Tropic.Mag.leftMark _ _ _ _ q94)
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q28 _ q11 _ (@Tropic.spot_intro q4 q28 15 _ 41 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q11 (@Tropic.Mag.rootMark q4 _))) _ q95
   have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q28 _ _ q35) _ q96
   have q98 := @Iff.mp _ (¬Tropic.Cmp q4 q40 q11 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q99 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))))))) 41 rfl rfl
   have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 14 q11 41 rfl rfl) q98 q15 _ q97 q99
   have q107 := Tropic.Mag.ofUnit _ _ q93 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q108 := Tropic.spot_intro q4 q28 2 (Scale.v locPrice) 41 rfl rfl
   have q110 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q113 := fun (q111 : Tropic.Good q4 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q111)
   have q118 := fun (q109 : Tropic.Cmp q4 q40 q16 q8) => have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q109 q113 (Tropic.Mag.rootMark q4 q40) :);
     have q115 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q110 _ q114) (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 14 q11 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) (@And.right _ _ (@QS_cmp _)) q14 q115 :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _
     (Tropic.spot_intro q4 q28 14 q11 41 rfl rfl) q98 q15 _ q116 (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q117 :)
   have q119 := Tropic.Mag.weak q4 q28 q93 q40 q16 (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) (Scale.v locPrice) (Tropic.Pack.spot (Nat.pow 41 2)) q108 (Tropic.Step.cost_ub _ _ q118) q113
     (Tropic.Mag.leftMark _ _ _ _ q94)
   have q120 := Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.cost_ub _ _ q118) q113
   have q121 := Tropic.Mag.weak _ _ _ _ _ _ q108 _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) (@And.left _ _ (@QS_cmp _)) q120 (@Tropic.Mag.rightMark q4 q93 _ q11 (Tropic.Mag.rootMark q4 q93))
   have q122 := Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q119 _ q121)
   have q123 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ q122 (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true))
   have q128 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q28 16 _ 41 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q94)
   have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q93 _ q35) _ q128
   let q132 := Tropic.Mag.join q4 q6 (Scale.v G)
   have q133 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q132)
   have q137 := Tropic.Mag.strong _ _ q132 _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q38 q15
   have q140 := Tropic.checked q4 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))) 41 rfl rfl
   let q144 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q146 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q147 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q146
   have q148 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q147
   have q149 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q145 q148
   have q150 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q6) q149
   let q151 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q147 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q144)
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q152 q145 q153
   have q156 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q146)
   have q159 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q145 q158
   have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := Tropic.spot_intro q4 q28 16 (Tropic.Step.cost q4 q6) 41 rfl rfl
   have q175 := Tropic.Mag.marked _ _ _ _ _ q92 (@Tropic.Mag.rightMark q4 _ q40 q11 (@Tropic.Mag.leftMark q4 _ _ q6 (@Tropic.Mag.rootMark q4 _)))
   have q176 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 14 q11 41 rfl rfl) _ _ q92 (Tropic.Step.cost_lb q4 q11) q14 (@Tropic.Mag.leftMark q4 _ q40 q11 (@Tropic.Mag.leftMark q4 _ _ q6 (@Tropic.Mag.rootMark q4 _)))
   have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q28 _ _ q35) _ (Tropic.Mag.plus _ _ _ _ q175 _ q176)
   have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 14 q11 41 rfl rfl) q98 q15 _ q177 q99
   let q179 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q40 q11) q6
   have q180 := Tropic.Mag.marked _ _ _ _ _ q166 (@Tropic.Mag.rightMark q4 q179 _ q6 (@Tropic.Mag.rootMark q4 q179))
   have q181 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q35) _ q180
   have q182 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q179 _ q6 (@Tropic.Mag.rootMark q4 q179))
   have q187 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q179 _ q35) 2
   have q188 := Tropic.Mag.plus _ _ _ _ q187 _ (Tropic.Mag.times _ _ _ _ q180 3)
   have q192 := Tropic.Mag.ofUnit _ _ q179 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q193 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ _ q108 (Tropic.Step.cost_ub _ _ q118) q113 q182
   have q194 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q179 _ q6 (@Tropic.Mag.rootMark q4 q179))
   have q195 := Tropic.Mag.weak _ _ _ _ _ _ q108 _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) (@And.left _ _ (@QS_cmp _)) q120 q194
   have q196 := Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.plus _ _ _ _ q193 _ q195)
   have q197 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ q196 (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true))
   have q208 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q146
   have q209 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q208 rfl
   let q210 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) q146
   have q211 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q72 q210
   have q213 := Tropic.Op.scaleMul q4 2 q25 q26 1 2 rfl (Tropic.Op.castRow q4 2)
   let q214 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q215 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q214
   have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q215 rfl
   have q217 := Tropic.X.NF.scale q4 q25 q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q214) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) q214) 0 2 1 0 rfl q213 (Tropic.X.NF.atom q4 q25) q216
   have q218 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q214 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q219 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q71
   let q220 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 2, 0⟩) q214
   have q221 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q4) q71 q220 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) q214) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q71 q218 q219
   have q222 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q19 q26) (Tropic.X.NF.atom q4 q19) q217 q221
   have q223 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q214)
   have q224 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q160 q223
   have q225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q25 q5) (Tropic.X.NF.atom q4 q25) (Tropic.X.NF.atom q4 q5) q224
   have q226 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q25 q5)) (Tropic.Op.eqSub q4 q25 q5) (QN_cast 506000000)
   have q227 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q208 rfl
   let q228 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 2, 0⟩) q146
   have q229 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q228 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) q214)
   have q230 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q227 q216 q229
   have q231 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q225 q226) q230
   have q232 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q228 q71
   have q233 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q4) q228 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) q214) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q71 q220) q71 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q4) q228 q71) q221 q232
   have q235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q146 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q236 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q71
   have q237 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) q228 q71 q210 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q71 q235 q236
   have q238 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q4) q72 q210 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q228 q71) q71 q80 q237 q79
   have q250 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q144
   have q251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q250 rfl
   have q252 := Tropic.X.D.good q4 true q27 false q19 q71 (Tropic.X.NF.atom q4 q19) (trop_hnatCast (HFinset.card r))
   have q253 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 2, 0⟩) q144) q71
   have q255 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q208 rfl
   have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q250 rfl
   let q257 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) q144
   have q258 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q228 q257
   have q259 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q255 q256 q258
   have q261 := Tropic.X.D.good _ _ q27 _ _ _ q225 (Tropic.Step.of_zero _ _ true q226)
   have q262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q208 rfl
   have q263 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q215 rfl
   have q264 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q210 q220
   have q265 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q146) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q214) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q4) (⟨0, 2, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q210 q220 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q210 q220) q262 q263 q264
   have q266 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q146 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q257 q220
   have q268 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q257 q220)
   have q269 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q266 q267 q268
   have q271 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q71 q220
   have q272 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q273 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q220
   have q274 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) q257 q220 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 2, 0⟩) q144) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q220 q272 q273
   have q275 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q274 q271
   have q285 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q286 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ _ q108 (Tropic.Step.cost_ub _ _ q118) q113 (Tropic.Mag.twoMark q4 q30)
   have q287 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q30 _ q5 (@Tropic.Mag.leftMark q4 q30 _ _ (Tropic.Mag.rootMark q4 q30)))
   have q288 := Tropic.Mag.weak _ _ _ _ _ _ q108 _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) (@And.left _ _ (@QS_cmp _)) q120 q287
   have q289 := Tropic.Mag.plus _ _ _ _ q285 _ (Tropic.Mag.plus _ _ _ _ q286 _ q288)
   have q290 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q16 41 rfl rfl) _ q289 (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true))
   have q298 := fun (q1 : ¬Ray.Mild (nGoal G) (X z r)) => have q9 := (fun (q2 : Tropic.Cmp q4 q6 q7 q8) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q2) :); have q32 := (Tropic.Mag.weak q4 q28 q30 (Scale.v G) q7 (Tropic.Pack.spot
     (Nat.pow 41 3)) (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q9) q31 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 _ q32 q33 :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q44) q50 :); have q55 := (Tropic.Mag.weak q4 q28 q53
     (Scale.v G) q7 (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q9) q54 :);
     have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 _ q55 q33 :); have q57 := (Tropic.Mag.joinOut _ _ _ _ q56
     (@Tropic.Mag.forceOut q4 q28 q53 q5 q8 _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ q45 q47 q15 _ (@Tropic.Mag.weak q4 q28 q53 _ _ _ q45 q8 _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) (@tall _ qi4)
     (Tropic.Step.cmp_z _ _ _ _ q47) q54) q49) :); have q63 := (fun (q52 : ¬Tropic.Cmp q4 (Scale.v G) q5 q8) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _
     (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q52 q15 _ q60 q43 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q61) :) :); have q64 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q63) :);
     have q65 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 q17) (@Iff.refl _) q64 :); have q69 := (Tropic.Step.prod_nz q4 q7 q7 q18 (Tropic.Op.powTwo q4 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q86 := (fun
     (q68 : ¬Tropic.Cmp q4 q40 q22 q20) => have q83 := (Tropic.X.D.small q4 false q22 false q20 q80 q74 q68 :); have q84 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q4 q20 1 2) (Tropic.X.D.donePos _ _ _ _ q83 q82) :);
     (Tropic.Step.cmp_link q4 (Scale.v locPrice) q18 q23 (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69 q84 :) :); have q90 := (fun (q87 : Tropic.Good q4 false false q22) => have q88 := (Tropic.Step.prod_left _ _ _ _
     (Tropic.Op.powSplit q4 q20 1 2) q87 :); (Tropic.Step.cmp_link q4 (Scale.v locPrice) q18 q23 (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69 q88 :) :); have q101 := (Tropic.Mag.ofUnit _ _ q93 _ (@Tropic.Mag.negUnit q4 q28 _
     (@Tropic.Mag.ofMul q4 q28 q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q18 _ (@Tropic.spot_intro q4 q28 8 q18 41 rfl rfl) (Tropic.Op.powTwo q4 q7) q69)) :);
     have q102 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q90 :); have q103 := (Tropic.Step.prod_nz q4 q20 q20 q21 (Tropic.Op.powTwo q4 q20) q102 q102 :); have q104 := (Tropic.Mag.ofMul q4 q28 q20 (Tropic.Pack.spot
     (Nat.pow 41 9)) (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.spot_intro q4 q28 10 q21 41 rfl rfl)
     (Tropic.Op.powTwo q4 q20) q103 :); have q105 := (Tropic.Mag.ofUnit q4 q28 q93 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 10)))) q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q28 q93 _ (@Tropic.Mag.ofUnit q4 q28 q93 _ (@Tropic.Mag.negUnit q4 q28 _ q35)) _ (@Tropic.Mag.strong q4 q28 q93 q6 q8 _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15)) _ (Tropic.Mag.plus _ _ _ _ q101 _ q105) :); have q124 := (Tropic.Mag.weak q4 q28 q93 (Scale.v locPrice) q18 (Tropic.Pack.spot
     (Nat.pow 41 8)) (Tropic.spot_intro q4 q28 8 q18 41 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.spot_intro q4 q28 12 q23 41 rfl rfl) (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69 q123 :); have q125 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 q28 q93 _ (@Tropic.Mag.ofMul q4 q28 q22 _ (@Tropic.spot_intro q4 q28 11 q22 41 rfl rfl) q21 _ (Tropic.spot_intro q4 q28 10 q21 41 rfl rfl) q23 _ (@Tropic.spot_intro q4 q28 12 q23 41 rfl rfl)
     (Tropic.Op.powSplit q4 q20 1 2) (@Tropic.Step.cmp_link q4 _ q18 q23 (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69))) _ q124 :); have q134 := (Tropic.Mag.weak q4 q28 q132 (Scale.v G) q7 (Tropic.Pack.spot (Nat.pow 41 3))
     (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q9) q133 :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 _ q134 q33 :); have q143 := (fun (q131 : Tropic.Promo q4 true q5 q17) => have q136 := (Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q131) (Tropic.Step.cmp_z _ _ _ _ q38) :); have q138 := (Tropic.Mag.weak q4 q28 q132 q40 q5 (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q17 (Tropic.Pack.spot
     (Nat.pow 41 7)) (Tropic.spot_intro q4 q28 7 q17 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q131) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q4 q132) :); have q139 := (Tropic.Mag.plus q4 q28 q132 (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) q137 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) q138 :);
     have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 7 q17 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q65 q136 _ q139 q140 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q141) :) :);
     have q155 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q5 true q17 q151 q150 q143) q154 :); have q163 := (fun (q130 : ¬Tropic.Promo q4 true q5 q6) => have q157 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q4 q5 _ q6 _
     (Tropic.X.NF.atom q4 q6) q130) q156 :); have q161 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q157 q155 q159) (Tropic.X.NF.atom q4 q5) q160 :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5)
     (Tropic.Op.ltNot q4 q12 q5) (@And.left _ _ (@Q_large _)) q161 :) :); have q164 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163) :); have q165 := (Tropic.Step.cmp_link _ q40 _ _ q164 (Tropic.Step.cmp_z _ _ _ _ q38) :);
     have q167 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 17 q6 41 rfl rfl) _ _ q166 (Tropic.Step.cost_lb q4 q6) q165 (Tropic.Mag.leftMark _ _ _ _ q94) :); have q168 := (Tropic.Mag.weak _ _ _ q40 _ _
     (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 17 q6 41 rfl rfl) q164 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.leftMark _ _ _ _ q94) :); have q169 := (Tropic.Mag.plus _ _ _ _ q129 _
     (Tropic.Mag.plus _ _ _ _ q167 _ q168) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q38 q15 _ q169 (@Tropic.checked q4 q28 _ 41 rfl
     (@Eq.refl Bool true)) :); have q172 := (fun (q91 : Tropic.Cmp q4 q40 q20 q8) => have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.plus q4 q28 q93 _ (@Tropic.Mag.weak q4 q28 q93 q40 q22 _
     (@Tropic.spot_intro q4 q28 11 q22 41 rfl rfl) q20 _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) (Classical.byContradiction q86) q90 (Tropic.Mag.leftMark _ _ _ _ q94)) _ (@Tropic.Mag.times q4 q28 q93 _
     (@Tropic.Mag.weak q4 q28 q93 q40 q20 _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) q8 _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q91 q102 (Tropic.Mag.leftMark _ _ _ _ q94)) 3)) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 _ (Tropic.Mag.plus _ _ _ _ q106 _ q126) (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :);
     have q171 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q100 q127) q170 :); (Tropic.Mag.finish _ _ q171 :) :); have q173 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q4) q172 :);
     have q183 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 17 q6 41 rfl rfl) _ _ q166 (Tropic.Step.cost_lb q4 q6) q165 q182 :); have q184 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) _ _
     (Tropic.spot_intro q4 q28 17 q6 41 rfl rfl) q164 (Tropic.Step.cmp_z _ _ _ _ q38) q182 :); have q185 := (Tropic.Mag.plus _ _ _ _ q181 _ (Tropic.Mag.plus _ _ _ _ q183 _ q184) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q38 q15 _ q185 (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :); have q189 := (Tropic.Mag.strong _ _ q179 _ _ _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 :); have q190 := (Tropic.Mag.plus _ _ _ _ q189 _ (@Tropic.Mag.ofUnit q4 q28 q179 _ (@Tropic.Mag.negUnit q4 q28 _
     (@Tropic.Mag.ofMul q4 q28 q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q18 _ (Tropic.spot_intro q4 q28 8 q18 41 rfl rfl) (Tropic.Op.powTwo q4 q7) q69))) :);
     have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q28 q179 _ q183 3) _ q190 :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 8 q18 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 12 q23 41 rfl rfl)
     (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69 q197 :); have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q28 q179 _ (@Tropic.Mag.ofMul q4 q28 q22 _ (@Tropic.spot_intro q4 q28 11 q22 41 rfl rfl) q21 _
     (Tropic.spot_intro q4 q28 10 q21 41 rfl rfl) q23 _ (Tropic.spot_intro q4 q28 12 q23 41 rfl rfl) (Tropic.Op.powSplit q4 q20 1 2) (@Tropic.Step.cmp_link q4 _ q18 q23 (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69))) _ q198 :);
     have q200 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q28 q179 _ q104) _ q199 :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 11 q22 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl)
     (Classical.byContradiction q86) q90 q182 :); have q206 := (fun (q174 : Tropic.Cmp q4 q40 q20 q5) => have q202 := (Tropic.Mag.plus _ _ _ _ q201 _ (@Tropic.Mag.plus q4 q28 q179 _ (@Tropic.Mag.times q4 q28 q179 _ q184 3) _
     (@Tropic.Mag.times q4 q28 q179 _ (@Tropic.Mag.weak q4 q28 q179 q40 q20 _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) q5 _ (Tropic.spot_intro q4 q28 4 q5 41 rfl rfl) q174 q102 q182) 3)) :); have q203 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q188 _ q191) _ (Tropic.Mag.plus _ _ _ _ q200 _ q202) :); have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 _ q203
     (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :); have q205 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q178 q186) q204 :); (Tropic.Mag.finish _ _ q205 :) :);
     have q207 := (Tropic.X.D.small q4 false q20 false q5 q147 (Tropic.X.NF.atom q4 q5) q206 :); have q212 := (Tropic.X.D.plus _ _ _ _ _ _ q173 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q207 q209) q211 :); have q241 := (fun
     (q67 : ¬Tropic.Cmp q4 q40 q20 q27) => have q234 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q222 q67) q231 q233 :); have q239 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q212 q234 q238) q74 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q90 q239 :) :); have q248 := (fun (q242 : Tropic.Cmp q4 q40 q27 q6) => have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q28 q179 _
     (@Tropic.Mag.weak q4 q28 q179 q40 q20 _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) q27 _ (@Tropic.spot_intro q4 q28 13 q27 41 rfl rfl) (Classical.byContradiction q241) q102 q182) 3) _ (@Tropic.Mag.times q4 q28 q179 _
     (@Tropic.Mag.weak q4 q28 q179 q40 q27 _ (@Tropic.spot_intro q4 q28 13 q27 41 rfl rfl) q6 _ (Tropic.spot_intro q4 q28 17 q6 41 rfl rfl) q242 (@Tropic.Step.cmp_link q4 q40 q20 q27 (Classical.byContradiction q241) q102) q182) 3) :);
     have q244 := (Tropic.Mag.plus _ _ _ _ q200 _ (Tropic.Mag.plus _ _ _ _ q201 _ q243) :); have q245 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q188 _ q191) _ q244 :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15 _ q245 (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :); have q247 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q178 q186) q246 :); (Tropic.Mag.finish _ _ q247 :) :); have q249 := (Tropic.X.D.small q4 true q27 true q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q144) (Tropic.X.NF.atom q4 q6) q248 :);
     have q254 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q249 q251) q252 q253 :); have q279 := (fun (q66 : ¬Tropic.Promo q4 true q27 q17) => have q260 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q150 q66) q259 :); have q270 := (Tropic.X.D.plus _ _ _ _ _ _ q260 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q261 q265) q269 :); have q276 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q254 q270 q275) q222 :); have q277 := (Tropic.Step.sign_zero _ _ q276 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q19 q26) (@reads_bound r)) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q241) q102 q277 :) :); have q280 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q279) :); have q281 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q241) q102 :);
     have q282 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q28 q30 _ q104) _ (@Tropic.Mag.ofUnit q4 q28 q30 _ (@Tropic.Mag.ofMul q4 q28 q22 _ (Tropic.spot_intro q4 q28 11 q22 41 rfl rfl) q21 _
     (Tropic.spot_intro q4 q28 10 q21 41 rfl rfl) q23 _ (Tropic.spot_intro q4 q28 12 q23 41 rfl rfl) (Tropic.Op.powSplit q4 q20 1 2) (@Tropic.Step.cmp_link q4 _ q18 q23 (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69))) :);
     have q283 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q28 q30 _ (@Tropic.Mag.negUnit q4 q28 _ (@Tropic.Mag.ofMul q4 q28 q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q18 _
     (Tropic.spot_intro q4 q28 8 q18 41 rfl rfl) (Tropic.Op.powTwo q4 q7) q69))) _ q282 :); have q284 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q28 q30 _ (@Tropic.Mag.ofUnit q4 q28 q30 _ (Tropic.Mag.negUnit _ _ _ q35)) _
     (@Tropic.Mag.times q4 q28 q30 _ (@Tropic.Mag.strong q4 q28 q30 q6 q8 _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 3 q7 41 rfl rfl) q9 q15) 2)) _ q283 :); have q291 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 8 q18 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 12 q23 41 rfl rfl) (@growth _ _ _ _ _ qi1 qi2 qi3 pos z r) q69 q290 :); have q292 := (Tropic.Mag.plus _ _ _ _ q291 _ (@Tropic.Mag.times q4 q28 q30 _
     (@Tropic.Mag.strong q4 q28 q30 _ q17 _ (Tropic.spot_intro q4 q28 7 q17 41 rfl rfl) q8 _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q65 (Tropic.Step.cmp_link _ q40 _ _ q280 q281)) 2) :); have q293 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q28 11 q22 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) (Classical.byContradiction q86) q90 (Tropic.Mag.twoMark q4 q30) :); have q294 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q28 q30 _
     (@Tropic.Mag.weak q4 q28 q30 q40 q20 _ (Tropic.spot_intro q4 q28 9 q20 41 rfl rfl) q27 _ (@Tropic.spot_intro q4 q28 13 q27 41 rfl rfl) (Classical.byContradiction q241) q102 (Tropic.Mag.twoMark q4 q30)) 3) _
     (@Tropic.Mag.times q4 q28 q30 _ (@Tropic.Mag.weak q4 q28 q30 q40 q27 _ (@Tropic.spot_intro q4 q28 13 q27 41 rfl rfl) q17 _ (Tropic.spot_intro q4 q28 7 q17 41 rfl rfl) q280 q281 (Tropic.Mag.twoMark q4 q30)) 3) :);
     have q295 := (Tropic.Mag.plus _ _ _ _ q292 _ (Tropic.Mag.plus _ _ _ _ q293 _ q294) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 7 q17 41 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q8 41 rfl rfl) q65
     (Tropic.Step.cmp_link _ q40 _ _ q280 q281) _ (Tropic.Mag.plus _ _ _ _ q284 _ q295) (@Tropic.checked q4 q28 _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q296) :)
   exact Classical.byContradiction q298)

end Stock

variable [Deep G] {R : NSA.Obj.{0}} [HFinite R] [Testable (Tape Dot R)]
    {pos : 0 < V.dim}

set_option maxHeartbeats 4000000 in
/-- Obtain stock from Fields output of `Produces`. `Keyed` kept separately
for recoding (`Rehearse`). -/
theorem farm {m : Menu Dot} {X : HFinset Dot → Tape Dot R → V.Flag}
    (l : Located ledgerD locPrice locTier LocStep V m X) :
    ∃ z : Stock (Tape Dot R) pos, Keyed (rich G) m z.pool := by
  have ll := l.legal_X
  let P s : (room (Tape Dot R) pos).Ray := ⟨X s,by exact fun I => Plot.app (ll I) (legal_auto s I)⟩
  have k : Keyed (rich G) m P := by
    refine ⟨l.reads, ?_, ?_⟩
    · intro s g h ok
      rw [Ray.Near, Ray.d2_comm, Ray.d2, mean, room_mass]
      dsimp only [P,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q2 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
       have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q2
       have q4 := @instHFiniteArr _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
       have q5 := @instHFiniteArr _ _ qi1 q4
       have q6 := @tape_nonempty Dot R
       have q7 := @fin G κ C (room (Tape Dot R) pos)
       have q8 := @ne G κ C (room (Tape Dot R) pos)
       let q9 := ravg fun w => Flag.d (X s w) (X s (HEquiv.eval (align g) w)) ^ 2
       let q10 := q9 / dim V
       let q11 := Scale.v locTier
       have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
       let q15 := Tropic.Step.one q14
       let q17 := Q 509999900
       have q19 := fun (q16 : Tropic.Good q14 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q14 true true q17) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q17 true q16)
       have q20 := Tropic.Step.cmp_link q14 q11 q17 q15 (@And.right _ _ (@QS_cmp _)) q19
       let q22 := Scale.R.val (Scale.res G q11)
       let q23 := q11 - q22
       let q24 := Tropic.Step.cost q14 q22
       have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q26 : (Tropic.Basis q14) := { base := 11, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q23) fun h => q15) (Tropic.fork q14 2 (fun h => q24) fun h => q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
         (fun h => q11) fun h => Tropic.Step.cost q14 q11) (Tropic.fork q14 6 (fun h => Scale.R.val q9 / Scale.R.val (dim V)) (Tropic.fork q14 7 (fun h => 2) fun h => Tropic.Op.sub q14 2 q11))) }
       have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q26 7 2 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _ (Tropic.Op.castRow q14 2)
       have q28 := Tropic.spot_intro q14 q26 8 (Tropic.Op.sub q14 2 q11) 11 rfl rfl
       have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 7 2 11 rfl rfl) (Tropic.Op.subRow q14 2 q11)
       have q30 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
       have q32 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 2 q11)) (Tropic.Op.leSub q14 2 q11) (Scale.two_le (QS 509999900))
       have q35 := fun (q21 : ¬Tropic.Promo q14 true q15 q11) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) q21 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 4))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q28 q32) :);
         (Tropic.Lin.finish q14 q26 true q15 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 1 (@Tropic.checked q14 q26 _ 11 rfl rfl)
            (Tropic.Step.pos_one q14) :)
       have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
       let q37 := Tropic.Step.two q14
       let q38 := Tropic.Mag.join q14 (Scale.v G) q11
       have q39 := Tropic.spot_intro q14 q26 5 (Tropic.Step.cost q14 q11) 11 rfl rfl
       have q40 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q37 _ _ q36 q20) (Tropic.Mag.twoMark q14 q38)
       have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q11 _ (@Tropic.spot_intro q14 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q14 _ _ q11 (@Tropic.Mag.rootMark q14 _))) _ q40
       have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl))) _ q41
       have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl)
       have q48 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q47)
       have q50 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q47)
       have q53 := fun (q51 : Tropic.Good q14 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
       have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q38)
       have q72 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q14 q26 _ (@Tropic.Lin.radd q14 q26 q23 _ (@Tropic.spot_intro q14 q26 0 q23 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) q11 _
         (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) (@Tropic.Op.subRow q14 q11 q22)))
       have q85 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q47)
       have q86 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl)
       have q89 := fun (q1 : ¬Much (rich G) q10 1) => have q45 := (fun (q44 : ¬Grow (rich G) 1 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q46 := (@Iff.mp _ (Tropic.Cmp q14 q22 q15 (Scale.R.val q9 / Scale.R.val (dim V)))
         (@RTrop.grow G (rich G) 1 q10) (Classical.byContradiction q45) :); have q58 := (fun (q49 : Tropic.Cmp q14 q37 q24 q15) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ _
         (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) q49 q53 (Tropic.Mag.twoMark q14 q11) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54)
         (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) q46 q20 q55 :);
         have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Located.gate _ R G κ C q3 qi1 _ _ _ _ V m X l s g h ok))
         (Tropic.Step.cmp_link _ _ _ _ q46 q20) _ q56 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ _
         (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (Tropic.Mag.twoMark q14 q38) :); have q60 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.cost_ub _ _ q58) q53 :);
         have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Scale.R.mod G (Scale.res G q11)) q60 q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ q48 _
         (Tropic.Mag.plus _ _ _ _ q59 _ q62) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ q63 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) q46 q20 q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) _ _
         (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Located.gate _ R G κ C q3 qi1 _ _ _ _ V m X l s g h ok)) (Tropic.Step.cmp_link _ _ _ _ q46 q20) _ q65 (@Tropic.checked q14 q26 _ 11 rfl rfl) :);
         have q68 := (fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 4 q11 11 rfl rfl) q12 q20 _ q42
         (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q66) :) :); have q69 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q68) :); have q70 := (@Iff.mp _
         (¬Tropic.Cmp q14 (Scale.v G) q15 q23) (@Iff.refl _) q69 :); have q78 := (fun (q73 : Tropic.Cmp q14 q37 q22 q11) => have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q26 q11 _ (@Tropic.Mag.weak q14 q26 q11 q37 q24 _
         (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.marked q14 q26 q11 q11 _ q39
         (@Tropic.Mag.rootMark q14 q11))) _ (@Tropic.Mag.plus q14 q26 q11 _ (@Tropic.Mag.weak q14 q26 q11 q37 q11 _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q37 _ _ q36 q20)
         (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.weak q14 q26 q11 q37 q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) q73 q60 (Tropic.Mag.twoMark q14 q11))) :);
         have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ q74 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _
         (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) q46 q20 q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
         (@Located.gate _ R G κ C q3 qi1 _ _ _ _ V m X l s g h ok)) (Tropic.Step.cmp_link _ _ _ _ q46 q20) _ q76 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
         have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) q78 :); have q83 := (fun (q71 : ¬Tropic.Cmp q14 q37 q22 q23) => have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q14 q26 0 q23 11 rfl rfl) q71 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q79 (Tropic.Pack.spot (Nat.pow 11 0)) q80 :); (Tropic.Lin.finish q14 q26 false q22 true
         (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q81) 0
         (@Tropic.checked q14 q26 _ 11 rfl rfl) q60 :) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q60 :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) _
         (@Tropic.Mag.plus q14 q26 _ _ (@Tropic.Mag.weak q14 q26 _ q37 q24 _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (@Tropic.Mag.twoMark q14 _)) _
         (@Tropic.Mag.weak q14 q26 _ q37 q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) q23 _ (Tropic.spot_intro q14 q26 0 q23 11 rfl rfl) (Classical.byContradiction q83) q60 (@Tropic.Mag.twoMark q14 _))) :);
         have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q70 q84 _ q87 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
       exact Classical.byContradiction q89)
    · intro s p
      rw [Ray.Near, Ray.d2_comm, Ray.d2, mean, room_mass]
      dsimp only [P,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q2 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
       have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q2
       have q4 := @instHFiniteArr _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
       have q5 := @instHFiniteArr _ _ qi1 q4
       have q6 := @tape_nonempty Dot R
       have q7 := @fin G κ C (room (Tape Dot R) pos)
       have q8 := @ne G κ C (room (Tape Dot R) pos)
       let q9 := ravg fun w => Flag.d (X s w) (X (himage p s) (HEquiv.eval (align (sew p)) w)) ^ 2
       let q10 := q9 / dim V
       let q11 := Scale.v locTier
       have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
       let q15 := Tropic.Step.one q14
       let q17 := Q 509999900
       have q19 := fun (q16 : Tropic.Good q14 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q14 true true q17) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q17 true q16)
       have q20 := Tropic.Step.cmp_link q14 q11 q17 q15 (@And.right _ _ (@QS_cmp _)) q19
       let q22 := Scale.R.val (Scale.res G q11)
       let q23 := q11 - q22
       let q24 := Tropic.Step.cost q14 q22
       have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q26 : (Tropic.Basis q14) := { base := 11, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q23) fun h => q15) (Tropic.fork q14 2 (fun h => q24) fun h => q22)) (Tropic.fork q14 5 (Tropic.fork q14 4
         (fun h => q11) fun h => Tropic.Step.cost q14 q11) (Tropic.fork q14 6 (fun h => Scale.R.val q9 / Scale.R.val (dim V)) (Tropic.fork q14 7 (fun h => 2) fun h => Tropic.Op.sub q14 2 q11))) }
       have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q26 7 2 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _ (Tropic.Op.castRow q14 2)
       have q28 := Tropic.spot_intro q14 q26 8 (Tropic.Op.sub q14 2 q11) 11 rfl rfl
       have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 7 2 11 rfl rfl) (Tropic.Op.subRow q14 2 q11)
       have q30 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
       have q32 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 2 q11)) (Tropic.Op.leSub q14 2 q11) (Scale.two_le (QS 509999900))
       have q35 := fun (q21 : ¬Tropic.Promo q14 true q15 q11) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) q21 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 4))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q28 q32) :);
         (Tropic.Lin.finish q14 q26 true q15 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 1 (@Tropic.checked q14 q26 _ 11 rfl rfl)
            (Tropic.Step.pos_one q14) :)
       have q36 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q35)
       let q37 := Tropic.Step.two q14
       let q38 := Tropic.Mag.join q14 (Scale.v G) q11
       have q39 := Tropic.spot_intro q14 q26 5 (Tropic.Step.cost q14 q11) 11 rfl rfl
       have q40 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q37 _ _ q36 q20) (Tropic.Mag.twoMark q14 q38)
       have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q11 _ (@Tropic.spot_intro q14 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q14 _ _ q11 (@Tropic.Mag.rootMark q14 _))) _ q40
       have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl))) _ q41
       have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl)
       have q48 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q47)
       have q50 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q47)
       have q53 := fun (q51 : Tropic.Good q14 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
       have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q38)
       have q72 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q14 q26 _ (@Tropic.Lin.radd q14 q26 q23 _ (@Tropic.spot_intro q14 q26 0 q23 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) q11 _
         (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) (@Tropic.Op.subRow q14 q11 q22)))
       have q85 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q47)
       have q86 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl)
       have q89 := fun (q1 : ¬Much (rich G) q10 1) => have q45 := (fun (q44 : ¬Grow (rich G) 1 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q46 := (@Iff.mp _ (Tropic.Cmp q14 q22 q15 (Scale.R.val q9 / Scale.R.val (dim V)))
         (@RTrop.grow G (rich G) 1 q10) (Classical.byContradiction q45) :); have q58 := (fun (q49 : Tropic.Cmp q14 q37 q24 q15) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ _
         (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) q49 q53 (Tropic.Mag.twoMark q14 q11) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54)
         (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) q46 q20 q55 :);
         have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Located.perm _ R G κ C q3 qi1 _ _ _ _ V m X l s p))
         (Tropic.Step.cmp_link _ _ _ _ q46 q20) _ q56 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ _
         (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (Tropic.Mag.twoMark q14 q38) :); have q60 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.cost_ub _ _ q58) q53 :);
         have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Scale.R.mod G (Scale.res G q11)) q60 q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ q48 _
         (Tropic.Mag.plus _ _ _ _ q59 _ q62) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ q63 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) q46 q20 q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) _ _
         (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Located.perm _ R G κ C q3 qi1 _ _ _ _ V m X l s p)) (Tropic.Step.cmp_link _ _ _ _ q46 q20) _ q65 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q68 := (fun
         (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 4 q11 11 rfl rfl) q12 q20 _ q42
         (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q66) :) :); have q69 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q68) :); have q70 := (@Iff.mp _
         (¬Tropic.Cmp q14 (Scale.v G) q15 q23) (@Iff.refl _) q69 :); have q78 := (fun (q73 : Tropic.Cmp q14 q37 q22 q11) => have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q26 q11 _ (@Tropic.Mag.weak q14 q26 q11 q37 q24 _
         (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.marked q14 q26 q11 q11 _ q39
         (@Tropic.Mag.rootMark q14 q11))) _ (@Tropic.Mag.plus q14 q26 q11 _ (@Tropic.Mag.weak q14 q26 q11 q37 q11 _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q37 _ _ q36 q20)
         (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.weak q14 q26 q11 q37 q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) q73 q60 (Tropic.Mag.twoMark q14 q11))) :);
         have q75 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) _ q74 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) _ _
         (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) q46 q20 q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 q26 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q14 q26 1 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
         (@Located.perm _ R G κ C q3 qi1 _ _ _ _ V m X l s p)) (Tropic.Step.cmp_link _ _ _ _ q46 q20) _ q76 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q14 q26 4 q11 11 rfl rfl) q78 :); have q83 := (fun (q71 : ¬Tropic.Cmp q14 q37 q22 q23) => have q80 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q26 0 q23 11 rfl rfl) q71 :);
         have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q79 (Tropic.Pack.spot (Nat.pow 11 0)) q80 :); (Tropic.Lin.finish q14 q26 false q22 true (Tropic.Pack.spot (Nat.pow 11 3))
         (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q81) 0 (@Tropic.checked q14 q26 _ 11 rfl rfl) q60 :) :);
         have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q60 :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) _ (@Tropic.Mag.plus q14 q26 _ _ (@Tropic.Mag.weak q14 q26 _ q37 q24 _
         (Tropic.spot_intro q14 q26 2 q24 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (@Tropic.Mag.twoMark q14 _)) _ (@Tropic.Mag.weak q14 q26 _ q37 q22 _
         (Tropic.spot_intro q14 q26 3 q22 11 rfl rfl) q23 _ (Tropic.spot_intro q14 q26 0 q23 11 rfl rfl) (Classical.byContradiction q83) q60 (@Tropic.Mag.twoMark q14 _))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q70 q84 _ q87 (@Tropic.checked q14 q26 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
       exact Classical.byContradiction q89)
  refine ⟨⟨P, by unfold P; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_mk J) (Plot.app (ll J) ‹Plot x›)) (plot_proof fun i I => Plot.app (ll I) (legal_auto (x i) I)), fun p s => ⟨_,k.perm s p⟩, ?_,?_,?_,?_,?_⟩,k⟩
  · exact Ray.ext (funext l.zero)
  · intro a b c d h; constructor
    rw [gap_eq,stat,mean,room_mass]
    dsimp only [P,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q2
     have q4 := @instHFiniteArr _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q5 := @instHFiniteArr _ _ qi1 q4
     have q6 := @tape_nonempty Dot R
     have q7 := @fin G κ C (room (Tape Dot R) pos)
     have q8 := @ne G κ C (room (Tape Dot R) pos)
     let q9 := ravg fun w => Flag.quadGap (X a w) (X b w) (X c w) (X d w)
     let q10 := q9 / dim V
     let q11 := Scale.v locTier
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Tropic.Step.one q14
     let q17 := Q 509999900
     have q19 := fun (q16 : Tropic.Good q14 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q14 true true q17) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q17 true q16)
     have q20 := Tropic.Step.cmp_link q14 q11 q17 q15 (@And.right _ _ (@QS_cmp _)) q19
     let q22 := Scale.R.val (Scale.res G q11)
     let q23 := q11 - q22
     let q24 := Tropic.Step.cost q14 q22
     let q25 := Scale.R.val q9 / Scale.R.val (dim V)
     have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q27 : (Tropic.Basis q14) := { base := 11, env := Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q23) fun h => q15) (Tropic.fork q14 2 (fun h => q24) fun h => q22)) (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h =>
       q11) fun h => Tropic.Step.cost q14 q11) (Tropic.fork q14 6 (fun h => q25) (Tropic.fork q14 7 (fun h => 2) fun h => Tropic.Op.sub q14 2 q11))) }
     have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q27 7 2 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) _ _ (Tropic.Op.castRow q14 2)
     have q29 := Tropic.spot_intro q14 q27 8 (Tropic.Op.sub q14 2 q11) 11 rfl rfl
     have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 7 2 11 rfl rfl) (Tropic.Op.subRow q14 2 q11)
     have q31 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
     have q33 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 2 q11)) (Tropic.Op.leSub q14 2 q11) (Scale.two_le (QS 509999900))
     have q36 := fun (q21 : ¬Tropic.Promo q14 true q15 q11) => have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) q21 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q29 q33) :);
       (Tropic.Lin.finish q14 q27 true q15 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 1 (@Tropic.checked q14 q27 _ 11 rfl rfl)
          (Tropic.Step.pos_one q14) :)
     have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
     let q38 := Tropic.Step.two q14
     let q39 := Tropic.Mag.join q14 (Scale.v G) q11
     have q40 := Tropic.spot_intro q14 q27 5 (Tropic.Step.cost q14 q11) 11 rfl rfl
     have q41 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q38 _ _ q37 q20) (Tropic.Mag.twoMark q14 q39)
     have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q11 _ (@Tropic.spot_intro q14 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q14 _ _ q11 (@Tropic.Mag.rootMark q14 _))) _ q41
     have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl))) _ q42
     have q45 := @Located.flat _ _ _ _ _ q3 qi1 _ _ _ _ _ _ _ l _ _ _ _ h
     have q46 := @Iff.mp _ (¬Tropic.Cmp q14 q11 q15 q25) (@Iff.refl _) q45
     have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl)
     have q51 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q50)
     have q53 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q50)
     have q56 := fun (q54 : Tropic.Good q14 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
     have q64 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q39)
     have q75 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q14 q27 _ (@Tropic.Lin.radd q14 q27 q23 _ (@Tropic.spot_intro q14 q27 0 q23 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) q11 _
       (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) (@Tropic.Op.subRow q14 q11 q22)))
     have q88 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q50)
     have q89 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl)
     have q92 := fun (q1 : ¬Much (rich G) q10 1) => have q48 := (fun (q47 : ¬Grow (rich G) 1 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q49 := (@Iff.mp _ (Tropic.Cmp q14 q22 q15 q25) (@RTrop.grow G (rich G) 1 q10)
       (Classical.byContradiction q48) :); have q61 := (fun (q52 : Tropic.Cmp q14 q38 q24 q15) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) q52 q56
       (Tropic.Mag.twoMark q14 q11) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q53 _ q57) (@Tropic.checked q14 q27 _ 11 rfl rfl) :);
       have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 6 q25 11 rfl rfl) q49 q20 q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q27 6 q25 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) q46 (Tropic.Step.cmp_link _ _ _ _ q49 q20) _ q59 (@Tropic.checked q14 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :);
       have q62 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q61) q56 (Tropic.Mag.twoMark q14 q39) :);
       have q63 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.cost_ub _ _ q61) q56 :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) (@Scale.R.mod G
       (Scale.res G q11)) q63 q64 :); have q66 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q62 _ q65) :); have q67 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) _ q66
       (@Tropic.checked q14 q27 _ 11 rfl rfl) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 6 q25 11 rfl rfl) q49 q20 q67 :);
       have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q27 6 q25 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) q46 (Tropic.Step.cmp_link _ _ _ _ q49 q20) _ q68 (@Tropic.checked q14 q27 _ 11 rfl rfl) :);
       have q71 := (fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 q15 11 rfl rfl) _ _ (@Tropic.spot_intro q14 _ 4 q11 11 rfl rfl) q12 q20 _ q43
       (@Tropic.checked q14 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q69) :) :); have q72 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q71) :); have q73 := (@Iff.mp _
       (¬Tropic.Cmp q14 (Scale.v G) q15 q23) (@Iff.refl _) q72 :); have q81 := (fun (q76 : Tropic.Cmp q14 q38 q22 q11) => have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q27 q11 _ (@Tropic.Mag.weak q14 q27 q11 q38 q24 _
       (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) q22 _ (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q61) q56 (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.marked q14 q27 q11 q11 _ q40
       (@Tropic.Mag.rootMark q14 q11))) _ (@Tropic.Mag.plus q14 q27 q11 _ (@Tropic.Mag.weak q14 q27 q11 q38 q11 _ (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q14 q11) (Tropic.Step.cmp_link _ q38 _ _ q37 q20)
       (Tropic.Mag.twoMark q14 q11)) _ (@Tropic.Mag.weak q14 q27 q11 q38 q22 _ (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) q76 q63 (Tropic.Mag.twoMark q14 q11))) :);
       have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) _ q77 (@Tropic.checked q14 q27 _ 11 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) _ _
       (Tropic.spot_intro q14 q27 6 q25 11 rfl rfl) q49 q20 q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q27 6 q25 11 rfl rfl) _ _ (Tropic.spot_intro q14 q27 1 q15 11 rfl rfl) q46
       (Tropic.Step.cmp_link _ _ _ _ q49 q20) _ q79 (@Tropic.checked q14 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q27 4 q11 11 rfl rfl) q81 :);
       have q86 := (fun (q74 : ¬Tropic.Cmp q14 q38 q22 q23) => have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q27 0 q23 11 rfl rfl) q74 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 4))) q82 (Tropic.Pack.spot (Nat.pow 11 0)) q83 :); (Tropic.Lin.finish q14 q27 false q22 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q84) 0 (@Tropic.checked q14 q27 _ 11 rfl rfl) q63 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q63 :);
       have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) _ (@Tropic.Mag.plus q14 q27 _ _ (@Tropic.Mag.weak q14 q27 _ q38 q24 _ (Tropic.spot_intro q14 q27 2 q24 11 rfl rfl) q22 _
       (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) (Tropic.Step.cost_ub _ _ q61) q56 (@Tropic.Mag.twoMark q14 _)) _ (@Tropic.Mag.weak q14 q27 _ q38 q22 _ (Tropic.spot_intro q14 q27 3 q22 11 rfl rfl) q23 _
       (Tropic.spot_intro q14 q27 0 q23 11 rfl rfl) (Classical.byContradiction q86) q63 (@Tropic.Mag.twoMark q14 _))) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q73 q87 _ q90 (@Tropic.checked q14 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
     exact Classical.byContradiction q92)
  · intro u
    rw [← Ray.d2_zero, Ray.d2, mean, room_mass]
    dsimp only [P,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     have q2 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q2
     have q4 := @instHFiniteArr _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q5 := @instHFiniteArr _ _ qi2 q4
     have q6 := @tape_nonempty Dot R
     have q7 := @fin G κ C (room (Tape Dot R) pos)
     have q8 := @ne G κ C (room (Tape Dot R) pos)
     let q9 := ravg fun w => Flag.d (X {u} w) 0 ^ 2
     let q10 := q9 / dim V
     let q11 := Scale.v locPrice
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := Tropic.Step.one q14
     let q17 := Q 100
     have q19 := fun (q16 : Tropic.Good q14 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q14 true true q17) (Tropic.Op.ltNot q14 (Tropic.Step.zero q14) q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q17 true q16)
     have q20 := Tropic.Step.cmp_link q14 q11 q17 q15 (@And.right _ _ (@QS_cmp _)) q19
     have q21 := @Nat.le_of_ble_eq_true (Nat.succ 100) 510000000 rfl
     have q22 := @Iff.mp _ (¬Tropic.Cmp q14 q17 (Q 510000000) q15) (@Iff.refl _) (Q_gap q21)
     let q23 := Scale.R.val (Scale.res G q11)
     let q24 := q11 - q23
     let q25 := Tropic.Step.cost q14 q11
     let q26 := Scale.R.val q9 / Scale.R.val (dim V)
     have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q28 := Tropic.Op.sub q14 2 q11
     let q29 : (Tropic.Basis q14) := { base := 11, env := Tropic.fork q14 4 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q24) fun h => q15) (Tropic.fork q14 2 (fun h => q25) (Tropic.fork q14 3 (fun h => q11) fun h => Q 510000000)))
                                         (Tropic.fork q14 6 (Tropic.fork q14 5 (fun h => q26) fun h => q23) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q23) (Tropic.fork q14 8 (fun h => 2) fun h => q28))) }
     have q30 := Tropic.spot_intro q14 q29 4 (Q 510000000) 11 rfl rfl
     let q31 := Tropic.Mag.join q14 q17 (Scale.v G)
     have q32 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q31)
     have q33 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q22) q32
     have q34 := Tropic.checked q14 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
     have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) _ _ q30 q22 q20 _ q33 q34
     have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl)
     have q37 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q36)
     let q39 := Tropic.Step.two q14
     have q46 := @Located.signal _ _ _ _ _ q3 qi2 _ _ _ _ _ _ _ l u
     have q48 := fun (q45 : ¬Tropic.Cmp q14 q11 q15 q26) => @Iff.mp _ (¬¬Grow q11 1 (Scale.R.val ((ravg fun x => Flag.d (X {u} x) 0 ^ 2) / dim V))) (@Iff.refl _) q46 (@Iff.mpr _ _ (@Iff.refl _) q45)
     have q49 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q20
     have q50 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q36)
     have q53 := fun (q51 : Tropic.Good q14 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
     have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q31)
     have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q29 7 _ 11 rfl rfl) (Tropic.Mag.rootMark q14 q23)
     have q87 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q14 q29 _ (@Tropic.Lin.rscale q14 q29 _ _ (@Tropic.spot_intro q14 q29 8 _ 11 rfl rfl) q15 _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) 1 2 (@Tropic.Op.castRow q14 2)) _
       (@Tropic.Lin.radd q14 q29 q28 _ (@Tropic.spot_intro q14 q29 9 q28 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q29 8 _ 11 rfl rfl) (@Tropic.Op.subRow q14 _ q11)))
     have q89 := @Iff.mp _ (Tropic.Good q14 true true q28) (Tropic.Op.leSub q14 2 q11) (Scale.two_le (QS 100))
     have q90 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q14 q29 9 q28 11 rfl rfl) q89
     have q93 := fun (q86 : ¬Tropic.Promo q14 true q15 q11) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) q86 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 3))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q90 :); (Tropic.Lin.finish q14 q29 true q15 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 1 (@Tropic.checked q14 q29 _ 11 rfl rfl) (Tropic.Step.pos_one q14) :)
     have q94 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93)
     have q98 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q36)
     have q99 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl)
     have q101 := Tropic.checked q14 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 1))) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
     have q103 := fun (q1 : ¬¬Much (price G) q10 1) => have q42 := (fun (q41 : ¬¬Grow (price G) 1 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q44 := (fun (q40 : Tropic.Cmp q14 q23 q15 q26) => Iff.mp (@Iff.refl _)
       (Classical.byContradiction q42) (@Iff.mpr _ _ (@RTrop.grow G _ _ q10) q40) :); have q58 := (fun (q38 : Tropic.Cmp q14 q39 q25 q15) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) _ _
       (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) q38 q53 (Tropic.Mag.twoMark q14 q23) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54)
       (@Tropic.checked q14 q29 _ 11 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q29 5 q26 11 rfl rfl) (Classical.byContradiction q48) q20 q55 :);
       have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q29 5 q26 11 rfl rfl) _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) q44 q49 _ q56 (@Tropic.checked q14 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :);
       have q59 := (Tropic.Mag.weak q14 q29 q31 q39 q25 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl)
       (Tropic.Step.cost_ub _ _ q58) q53 (Tropic.Mag.twoMark q14 q31) :); have q60 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.cost_ub _ _ q58) q53 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q60 q61 :); have q63 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q59 _ q62) :);
       have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) _ q63 (@Tropic.checked q14 q29 _ 11 rfl rfl) :); have q65 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) q64 :);
       have q66 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) (Tropic.Step.cost_lb q14 q11) q60 (Tropic.Mag.twoMark q14 q31) :);
       have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q36) _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q70 := (fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q11 q15) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) _ _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) q12 q20 _ q67 (@Tropic.checked q14 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q68) :) :);
       have q71 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q70) :); have q72 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q24) (@Iff.refl _) q71 :); have q81 := (fun
       (q74 : Tropic.Promo q14 true q11 q23) => have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.weak q14 q29 q23 q39 q23 _ (Tropic.spot_intro q14 q29 6 q23 11 rfl rfl) _ _ (@Tropic.spot_intro q14 q29 7 _ 11 rfl rfl)
       (@Tropic.Step.cost_lb q14 q23) (@Tropic.Step.cmp_link q14 q39 q11 q23 (@Tropic.Step.promo_cmp q14 q11 q23 _ q74) q60) (Tropic.Mag.twoMark q14 q23)) :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q14 q29 q23 _
       (@Tropic.Mag.weak q14 q29 q23 q39 q25 _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (Tropic.Mag.twoMark q14 q23)) _
       (@Tropic.Mag.weak q14 q29 q23 q39 q11 _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) q23 _ (Tropic.spot_intro q14 q29 6 q23 11 rfl rfl) (@Tropic.Step.promo_cmp q14 q11 q23 _ q74) q60 (Tropic.Mag.twoMark q14 q23))) :);
       have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) _ q77 (@Tropic.checked q14 q29 _ 11 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) _ _
       (Tropic.spot_intro q14 q29 5 q26 11 rfl rfl) (Classical.byContradiction q48) q20 q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q29 5 q26 11 rfl rfl) _ _
       (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) q44 q49 _ q79 (@Tropic.checked q14 q29 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q14 q29 6 q23 11 rfl rfl) q81 :); have q96 := (fun (q73 : ¬Tropic.Promo q14 true q11 q24) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q29 0 q24 11 rfl rfl) q73 :);
       have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q29 _ q11 _
       (@Tropic.Lin.radd q14 q29 q24 _ (@Tropic.spot_intro q14 q29 0 q24 11 rfl rfl) q23 _ (@Tropic.spot_intro q14 q29 6 q23 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) (@Tropic.Op.subRow q14 q11 q23))) _ q84 :);
       (Tropic.Lin.finish q14 q29 true q11 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
       (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q85 0
       (@Tropic.checked q14 q29 _ 11 rfl rfl) q94 :) :); have q97 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) _
       (@Tropic.Mag.plus q14 q29 _ _ (@Tropic.Mag.weak q14 q29 _ q39 q25 _ (Tropic.spot_intro q14 q29 2 q25 11 rfl rfl) q11 _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) (Tropic.Step.cost_ub _ _ q58) q53 (@Tropic.Mag.twoMark q14 _)) _
       (@Tropic.Mag.weak q14 q29 _ q39 q11 _ (Tropic.spot_intro q14 q29 3 q11 11 rfl rfl) q24 _ (Tropic.spot_intro q14 q29 0 q24 11 rfl rfl) q97 q60 (@Tropic.Mag.twoMark q14 _))) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q14 q29 0 q24 11 rfl rfl) _ _ (Tropic.spot_intro q14 q29 1 q15 11 rfl rfl) q72 (Tropic.Step.cmp_link _ q39 _ _ q97 q60) _ q100 q101 :); (Tropic.Mag.finish _ _ q102 :)
     exact Classical.byContradiction q103)
  · intro s
    rw [← Ray.d2_zero, Ray.d2, mean, room_mass]
    exact l.growth s
  · intro s i a b t
    rw [smoke, stat, mean, room_mass]
    dsimp only [P,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
    have : Q i ≼ₐ[G.v] 1 := by
      have : i < 510000000 := by omega
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       let q5 := Tropic.Step.zero q4
       have q7 := fun (q2 : Tropic.Good q4 false false (Q i)) => @Iff.mp (0 < Q i) (¬Tropic.Good q4 true true (Q i)) (Tropic.Op.ltNot q4 q5 (Q i)) (And.left (Q_large i)) (Tropic.Step.of_zero q4 (Q i) true q2)
       have q8 := Tropic.Step.cmp_link q4 (Scale.v (QS i)) (Q i) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp i)) q7
       let q10 := Q 510000000
       have q12 := fun (q9 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q5 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q10 true q9)
       have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q10) (Tropic.fork q4 2 (fun h => Q i) fun h => Tropic.Step.cost q4 (Q i)) }) 1 q10 7 rfl rfl
       have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q10) (Tropic.fork q4 2 (fun h => Q i) fun h => Tropic.Step.cost q4 (Q i)) }) 0
         (Tropic.Step.one q4) 7 rfl rfl
       have q15 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Q i) (Scale.v G))
       have q16 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (@tall _ qi1) q12 (Tropic.Mag.rightMark _ _ _ _ q15)
       have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Q i) q10 (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap this)
       have q18 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q10) (Tropic.fork q4 2 (fun h => Q i) fun h => Tropic.Step.cost q4 (Q i)) }) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
       have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q13 q17 q8 _ q16 q18
       have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl)
         (@Tropic.Mag.leftMark q4 _ _ _ q15)) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) q7 (@Tropic.Mag.twoMark q4 _)))
       have q23 := fun (q1 : ¬Grow (Scale.v G) (Q i) 1) => have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q1 q8 _ q20 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q21) :)
       exact Classical.byContradiction q23)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Q i
     let q3 := Scale.res G q2
     have q4 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
     have q5 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q4
     have q6 := @instHFiniteArr _ _ q5 (@instHFiniteFixedOfFinite _ Bool.instFinite)
     have q7 := @instHFiniteArr _ _ qi1 q6
     have q8 := @tape_nonempty Dot R
     have q9 := @fin G κ C (room (Tape Dot R) pos)
     have q10 := @ne G κ C (room (Tape Dot R) pos)
     let q11 := ravg fun w => Flag.excess (X s w) 0 (Scale.res G (Q (i + 2)))
     let q12 := q11 / dim V
     have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
     let q16 := Scale.R.val q3
     let q17 := q2 - q16
     let q20 := Tropic.Step.one q15
     let q21 := Tropic.Step.cost q15 q16
     let q22 : (Tropic.Basis q15) := { base := 9, env := Tropic.fork q15 2 (Tropic.fork q15 0 (fun h => q17) (Tropic.fork q15 1 (fun h => q20) fun h => q2)) (Tropic.fork q15 3 (fun h => q16) (Tropic.fork q15 4 (fun h => q21) fun h =>
       Scale.R.val q11 / Scale.R.val (dim V))) }
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) (Tropic.Op.subRow q15 q2 q16)
     have q24 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzNeg _ _ _ q23)
     let q26 := Tropic.Step.two q15
     have q32 := fun (q30 : Tropic.Good q15 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q15 true true q2) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q2) (And.left (Q_large i)) (Tropic.Step.of_zero q15 q2 true q30)
     have q33 := Tropic.Step.cmp_link q15 (Scale.v (QS i)) q2 q20 (@And.right _ _ (@QS_cmp i)) q32
     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl)
     have q35 := Tropic.Mag.ofUnit _ _ (Scale.v (QS i)) _ (Tropic.Mag.negUnit _ _ _ q34)
     have q37 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q34)
     have q40 := fun (q38 : Tropic.Good q15 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
     have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q50 := @Iff.mp _ (¬Tropic.Cmp q15 q26 q2 q20) (Iff.refl (¬Grow 2 q2 1)) (And.right (Q_large i))
     have q51 := Tropic.checked q15 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
     have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) (@And.right _ _ (@QS_cmp i)) q32 (Tropic.Mag.rootMark q15 (Scale.v (QS i)))
     have q68 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q34)
     have q69 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl)
     have q71 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q20 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) this)
     have q72 := Tropic.checked q15 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 1))) (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
     have q82 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) q50 q33
     have q84 := Tropic.checked q15 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
     have q86 := fun (q1 : ¬Much q3 q12 1) => have q28 := (fun (q27 : ¬Grow q3 1 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q29 := (@Iff.mp _ (Tropic.Cmp q15 q16 q20 (Scale.R.val q11 / Scale.R.val (dim V)))
       (@RTrop.grow G q3 1 q12) (Classical.byContradiction q28) :); have q74 := (fun (q18 : Tropic.Promo q15 true q2 q16) => have q45 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q32 :);
       have q46 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) (Tropic.Step.cost_lb q15 q16) q45 (Tropic.Mag.rootMark q15 q26) :);
       have q47 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q18) q32 (Tropic.Mag.rootMark q15 q26) :); have q53 := (fun
       (q36 : Tropic.Cmp q15 q26 q21 q20) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) q36 q40 (Tropic.Mag.rootMark q15 q26) :);
       have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q37 _ q41) (@Tropic.checked q15 q22 _ 9 rfl rfl) :); have q43 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q34) _ q43 :); have q48 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) :);
       have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) q50 q33 _ q48 q51 :); (Tropic.Mag.finish _ _ q52 :) :);
       have q54 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) (Tropic.Step.cost_ub _ _ q53) q40 (Tropic.Mag.twoMark q15 (Scale.v (QS i))) :); have q61 := (fun
       (q25 : Tropic.Cmp q15 q26 q16 q2) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) q25 q45 (Tropic.Mag.twoMark q15 (Scale.v (QS i))) :);
       have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q54) _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) _ q57
       (@Tropic.checked q15 q22 _ 9 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) _ _ (@Tropic.spot_intro q15 q22 5 _ 9 rfl rfl) q29 q33 q58 :);
       have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q22 5 _ 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Located.tails _ R G κ C q5 qi1 _ _ _ _ V m X l s _ _
       (@LocStep.two i a b) t)) (Tropic.Step.cmp_link _ _ _ _ q29 q33) _ q59 (@Tropic.checked q15 q22 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) q61 :); have q66 := (fun (q19 : ¬Tropic.Promo q15 false q16 q17) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) q19 :);
       have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q62 (Tropic.Pack.spot (Nat.pow 9 0)) q63 :); (Tropic.Lin.finish q15 q22 true q16 true (Tropic.Pack.spot (Nat.pow 9 3))
       (@Tropic.spot_intro q15 _ 3 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q64) 0 (@Tropic.checked q15 q22 _ 9 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q18) :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q69) _ (@Tropic.Mag.plus q15 q22 _ _
       (@Tropic.Mag.weak q15 q22 _ q26 q21 _ (Tropic.spot_intro q15 q22 4 q21 9 rfl rfl) q16 _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) (Tropic.Step.cost_ub _ _ q53) q40 (@Tropic.Mag.twoMark q15 _)) _
       (@Tropic.Mag.weak q15 q22 _ q26 q16 _ (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) q17 _ (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) q67 q45 (@Tropic.Mag.twoMark q15 _))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) q71 (Tropic.Step.cmp_link _ q26 _ _ q67 q45) _ q70 q72 :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q15 q22 3 q16 9 rfl rfl) q74 :); have q80 := (fun (q13 : ¬Tropic.Promo q15 true q2 q17) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) q13 :);
       have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 _ _ q2 _
       (@Tropic.Lin.radd q15 _ q17 _ (@Tropic.spot_intro q15 _ 0 q17 9 rfl rfl) q16 _ (@Tropic.spot_intro q15 _ 3 q16 9 rfl rfl) q2 _ (@Tropic.spot_intro q15 _ 2 q2 9 rfl rfl) (@Tropic.Op.subRow q15 q2 q16))) _ q77 :);
       (Tropic.Lin.finish q15 q22 true q2 true (Tropic.Pack.spot (Nat.pow 9 2)) (@Tropic.spot_intro q15 _ 2 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
       (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q78 0
       (@Tropic.checked q15 q22 _ 9 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q2) (And.left (Q_large i))) :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :);
       have q83 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q15 q22 2 q2 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) q81 q32 (Tropic.Mag.twoMark q15 (Scale.v G)) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q15 q22 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q15 q22 1 q20 9 rfl rfl) q71 (Tropic.Step.cmp_link _ q26 _ _ q81 q32) _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) q84 :); (Tropic.Mag.finish _ _ q85 :)
     exact Classical.byContradiction q86)

end OAI.NumberTheory.RankCircuits.XTR.Player
