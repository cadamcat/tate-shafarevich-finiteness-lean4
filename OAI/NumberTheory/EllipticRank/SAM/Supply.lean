-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.SAM.Climb
public import OAI.NumberTheory.EllipticRank.SAM.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock

/-- A slim expanding site with tiny ticket count. -/
structure Site (c : Clock G) (V : C.Obj) where
  I : NSA.Obj.{0}
  J : NSA.Obj.{0}
  slim : Slim c I
  tiny : Tiny c J
  p : Net I J
  expands :
    letI := slim.testable
    letI := tiny.testable
    letI := slim.ne
    letI := tiny.ne
    Expands c.d V p

variable {c : Clock G}
namespace Site
variable (s : Site c V)

instance : Testable s.I := s.slim.testable
instance : Testable s.J := s.tiny.testable
instance : Nonempty s.I := s.slim.ne
instance : Nonempty s.J := s.tiny.ne

end Site

/-- Site with balanced projection onto any slim space. -/
def Supply (c : Clock G) (V : C.Obj) : Prop :=
  ∀ {A : NSA.Obj.{0}}, Slim c A → ∃ s : Site c V, ∃ g : s.I ⟶ᵢ A, Balanced g

namespace Zig
variable {U J A : NSA.Obj.{0}} {b t : ℕˢ}

def size (b h : ℕˢ) := b * ((2:ℕˢ)^h - 1)

theorem bits (x : Bits U b) (h : ℕˢ) : Bits (Window U h) (size b h) := by
  unfold Bits; rw [card,x]; (suffices q0 : ∀ {x5 : ℕ}, ∀ (x6 : ℕ), @Eq ℕ (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) ^ x5) (@HSub.hSub ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) ^ x6) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@HPow.hPow ℕ ℕ ℕ _
                               (Nat.cast (nat_lit 2)) (@HMul.hMul ℕ ℕ ℕ _ x5 (@HSub.hSub ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) ^ x6) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q7 : (NSA.Obj.El (fixed ℕ)) := 2 ^ h - 1
                                have q8 := @instPowHy._proof_1 ℕ ℕ NPow.toPow ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :) q7
                                have q11 := @instSubHy._proof_1 ℕ instSubNat ((2 ^ h : (NSA.Obj.El (fixed ℕ))) :) 1
                                have q28 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
                                  have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _ (@Transfer.Prog.models_push q1 _ _ _ _ b _ q2
                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                  ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q9 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 h q4) =>
                                  have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 h) _ (@Transfer.Prog.models_push q1 _ _ _ _ h _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                  (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ h : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
                                  Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q1 ℕ 1) :);
                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => Nat.cast 2 ^ q4 i - 1 :) q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@instMulHy._proof_1 ℕ instMulNat b q7) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ b _ q2 (@Transfer.Prog.models_empty q1) q3)
                                  (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (size b h) _ (fun i => q2 i * (Nat.cast 2 ^ q4 i - 1) :) q16 q17 :);
                                  have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (size b h)) _ q18 :); have q20 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q15) q19 :);
                                  have q22 := (fun (q21 : ShelfModel.Sample) => @q0 (q2 q21) (q4 q21) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                exact Transfer.doneClose _ _ q28); clear b bits x h; intro b h); rw [pow_mul]

theorem size_mono {i h : ℕˢ} (l : i ≤ h) : size b i ≤ size b h := by
  (suffices q0 : ∀ {x5 : ℕ}, ∀ {x6 : ℕ}, (x5 ≤ x6) → ∀ {x8 : ℕ}, @LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _ x8 (@HSub.hSub ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) ^ x5) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@HMul.hMul ℕ ℕ ℕ _ x8 (@HSub.hSub ℕ ℕ ℕ _
     (Nat.cast (nat_lit 2) ^ x6) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q14 : (NSA.Obj.El (fixed ℕ)) := 2 ^ i
      let q23 : (NSA.Obj.El (fixed ℕ)) := 2 ^ h
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q38 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 h q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q37 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 i) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ i q2 q3 q9)) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ ((fun i => Nat.cast 2 ^ q2 (q9.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) q16 :); have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q9.stage ℕ 1) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q14 1) _ q18 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 h) _ (@Transfer.Prog.models_push _ _ _ _ _ h _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _))
        (@Rep.reidx q1 _ _ h q4 q5 q9)) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ ((fun i => Nat.cast 2 ^ q4 (q9.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q9.stage ℕ 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q23 1) _ q26 :);
        have q35 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage b q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q14 - 1) _ (fun i => Nat.cast 2 ^ q2 (q9.run i) - 1 :) q15 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat b
        (q14 - 1)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (size b i) _ (fun i => q11 i * (Nat.cast 2 ^ q2 (q9.run i) - 1) :) (@Transfer.Prog.models_empty q9.stage) q21 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q23 - 1) _ (fun i => Nat.cast 2 ^ q4 (q9.run i) - 1 :) q15 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat b
        (q23 - 1)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (size b h) _ (fun i => q11 i * (Nat.cast 2 ^ q4 (q9.run i) - 1) :) q22 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => @q0 _ _ (q10 q32) (q11 q32) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q31 q33) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q9.stage Type ℕ) q35 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
      exact Transfer.doneClose _ _ q42); clear b size_mono i h l; intro i h l b); gcongr

theorem choose (x : Bits U b) (p : 1 ≤ b) (ub : b ≤ c.q) (sa : Slim c A) :
    ∃ h : ℕˢ, (h : ℝˢ) ≼ c.L ∧
      (∀ i ≤ h, Slim c (Window U i)) ∧
      ∃ g : Window U h ⟶ᵢ A, Balanced g := by
  obtain ⟨n,e,r⟩ := sa
  have r5 : n+1 ≤ c.q ^ 5 := by (set_option backward.isDefEq.respectTransparency false in
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.two q4
                                 have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q7 := Tropic.Step.one q4
                                 have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                 have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                                 have q11 := Tropic.X.NF.scale q4 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩)
                                   (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2) (Tropic.X.NF.one q4) q10
                                 have q14 := fun (q2 : ¬Tropic.Cmp q4 q5 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q4) q2 :); have q12 := (Tropic.X.D.donePos _ _ _ _
                                   (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12) :)
                                 have q17 := fun (q15 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q15)
                                 have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                                 let q19 : (Hy ℝ) := hnatCast (Clock.q c)
                                 let q21 := Tropic.Op.pow q4 q19 1
                                 have q22 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q4 q19)
                                 have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                 have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                 have q25 := Tropic.X.NF.scale q4 q19 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                   (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                   (Tropic.X.NF.setup q4)))) 0 1 0 0 rfl q22 (Tropic.X.NF.atom q4 q19) q24
                                 have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q31 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q19 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                 have q32 := fun (q20 : Tropic.Good q4 false false q21) => have q26 := (Tropic.X.D.good _ _ q19 _ _ _ q25 (Tropic.Step.of_zero _ _ true q20) :); have q29 := (Tropic.X.D.doneNeg _ _ _ _ _
                                   (Tropic.X.D.negate _ _ _ _ _ q26 q27) (Tropic.X.NF.atom q4 q19) q28 :); have q30 := (Tropic.Step.sign_zero q4 q19 (Cash.NSARules.nat_nonneg (Clock.q c)) q29 :); (Tropic.Step.cmp_z _ _ _ _ q31 q30 :)
                                 have q33 := Tropic.Step.prod_nz q4 q19 q19 (Tropic.Op.pow q4 q19 2) (Tropic.Op.powTwo q4 q19) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q31)
                                 have q34 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q4 q19 1 2) q32 q33
                                 let q35 := q19 ^ 5
                                 have q36 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 2 q21 31 rfl rfl
                                 have q37 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 3 (Tropic.Op.pow q4 q19 2) 31 rfl rfl
                                 have q38 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 4 (Tropic.Op.pow q4 q19 3) 31 rfl rfl
                                 have q39 := Tropic.Mag.ofMul _ _ _ _ q36 _ _ q37 _ _ q38 (Tropic.Op.powSplit q4 q19 1 2) q34
                                 have q40 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q39)
                                 have q41 := Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofMul q4 _ _ _ q37 _ _ q38 q35 _ (@Tropic.spot_intro q4 _ 5 q35 31 rfl rfl) (@Tropic.Op.powSplit q4 q19 2 3) (@Tropic.Step.prod_nz q4 _ _ q35
                                   (@Tropic.Op.powSplit q4 q19 2 3) q33 q34))
                                 have q42 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.ofUnit _ _ q5 _ q41)
                                 have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q5 _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 31 rfl rfl))) _ q42
                                 have q44 := Tropic.Mag.ofUnit _ _ q5 _ (@Tropic.Mag.ofMul q4 _ _ _ q37 _ _ q37 _ _ (@Tropic.spot_intro q4 _ 6 _ 31 rfl rfl) (@Tropic.Op.powSplit q4 q19 2 2) (@Tropic.Step.prod_nz q4 _ _ _
                                   (@Tropic.Op.powSplit q4 q19 2 2) q33 q33))
                                 let q47 : (Hy ℝ) := hnatCast (Clock.q c ^ 5)
                                 have q48 := Tropic.Op.aliasEq q4 q47 q35 (Cash.NSARules.nat_pow (Clock.q c) 5)
                                 have q49 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 2 q9
                                 have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                 have q51 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 1 q9
                                 have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                 have q53 := Tropic.X.NF.mul _ q19 q19 (Tropic.Op.pow q4 q19 2) _ _ _ (Tropic.Op.powTwo q4 q19) (Tropic.X.NF.atom q4 q19) (Tropic.X.NF.atom q4 q19) q52
                                 have q54 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q4 q19 1 2) q25 q53 q50
                                 have q55 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q19 _ _ _ 2 3 q9
                                 have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                 have q57 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q4 q19 2 3) q53 q54 q56
                                 let q58 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                 have q59 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q58
                                 have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                                 let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q58
                                 have q62 := Tropic.X.NF.scale q4 q35 q47 q61 q61 0 1 0 0 rfl q48 q57 q60
                                 have q65 := fun (q46 : ¬Tropic.Cmp q4 q5 q35 q47) => have q63 := (Tropic.X.D.small q4 false q35 false q47 q61 q62 q46 :);
                                   (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q4 q19 2 3) q33 q34 (Tropic.X.D.donePos _ _ _ _ q63 q57) :)
                                 have q66 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q4 q19 2 3) q33 q34
                                 have q68 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 0 q7 31 rfl rfl
                                 have q69 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.ofOne _ _ _ q68)
                                 have q70 := Tropic.Mag.ofUnit _ _ q5 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofMul q4 _ q19 _ (@Tropic.spot_intro q4 _ 1 q19 31 rfl rfl) q19 _ (@Tropic.spot_intro q4 _ 1 q19 31 rfl rfl) _ _ q37
                                   (Tropic.Op.powTwo q4 q19) q33))
                                 have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q70 2) _ q40
                                 have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 4) _ q71
                                 have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q5 _ q41) _ (@Tropic.Mag.times q4 _ q5 _ (@Tropic.Mag.strong q4 _ q5 q5 q7 _ q68 q19 _ (@Tropic.spot_intro q4 _ 1 q19 31 rfl rfl) q31 q18) 4)
                                 have q76 := fun (q74 : ¬Tropic.Cmp q4 q5 q19 q21) => have q75 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q25 q74) (Tropic.X.NF.atom q4 q19) :); (Tropic.Step.cmp_z _ _ _ _ q31 q75 :)
                                 have q77 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q19 31 rfl rfl) _ _ q36 (Classical.byContradiction q76) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 q5)
                                 have q81 := fun (q67 : Tropic.Cmp q4 q5 q35 q7) => have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.weak q4 _ q5 q5 q35 _ (@Tropic.spot_intro q4 _ 5 q35 31 rfl rfl) q7 _ q68 q67 q66
                                   (Tropic.Mag.rootMark q4 q5)) :); have q79 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q73 _ q78) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                   (@Tropic.spot_intro q4 _ 0 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 q19 31 rfl rfl) q31 q18 _ q79 (@Tropic.checked q4 _ _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
                                 have q82 := Tropic.X.D.small _ true _ true q7 _ (Tropic.X.NF.one q4) q81
                                 have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                 have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q87 : (Hy ℝ) := hnatCast (n + 1)
                                 have q88 := Tropic.Op.aliasEq q4 q87 (hnatCast n + hnatCast 1) (Cash.NSARules.nat_add n 1)
                                 let q89 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ)
                                   (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q84)
                                 have q90 := Tropic.Op.aliasEq q4 (hnatCast 1) q7 Cash.NSARules.nat_one
                                 have q91 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                 have q92 := Tropic.X.NF.scale q4 q7 (hnatCast 1) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                   (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 1 0 0 rfl q90 (Tropic.X.NF.one q4) q91
                                 have q93 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q84) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                   (Tropic.X.NF.setup q4)))
                                 have q94 := Tropic.X.NF.add q4 (hnatCast n) (hnatCast 1) (hnatCast n + hnatCast 1) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q84) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                   (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) q89 rfl (Tropic.X.NF.atom q4 (hnatCast n)) q92 q93
                                 have q95 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q84
                                 have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                 have q97 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ)
                                   (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q84)
                                 have q98 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q91 q96 q97
                                 have q99 := Tropic.X.NF.scale q4 (hnatCast n + hnatCast 1) q87 q89 q89 0 1 0 0 (@Eq.refl Bool true) q88 q94 q98
                                 have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q101 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                 have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q100 q101
                                 have q103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q102 q97
                                 have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q87 q47) q99 q62 q103
                                 have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q110 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                   (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q58))
                                 have q111 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q109 q110
                                 have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q58)
                                 have q115 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q113 q114
                                 have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q124 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 7 (hnatCast n) 31 rfl rfl
                                 have q125 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 6 (q19 ^ 4 :) 31 rfl rfl
                                 have q128 := Tropic.spot_intro q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h =>
                                   hnatCast n)) } : (Tropic.Basis q4)) :) 1 q19 31 rfl rfl
                                 have q129 := Tropic.checked q4 (({ base := 31, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => q21) fun h => Tropic.Op.pow q4 q19 2))
                                                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Op.pow q4 q19 3) fun h => q35) (Tropic.fork q4 6 (fun h => q19 ^ 4) fun h => hnatCast n)) } : (Tropic.Basis q4)) :)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))
                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) 31 rfl rfl
                                 have q131 := fun (q1 : (¬n + 1 ≤ Clock.q c ^ 5 :)) => have q107 := (fun (q105 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q87 q47)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _)
                                   (@Tropic.Step.sign_cover q4 _ q105)) :); have q108 := (Tropic.X.D.good _ _ q35 _ _ _ q104 (Classical.byContradiction q107) :); have q122 := (fun (q45 : ¬Tropic.Cmp q4 q5 q35 (hnatCast n)) =>
                                   have q85 := (Tropic.X.D.small q4 true q35 true (hnatCast n) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q84) (Tropic.X.NF.atom q4 (hnatCast n)) q45 :);
                                   have q112 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q85 q86) q108 q111 :); have q116 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q82 q83) q112 q115 :);
                                   have q117 := (Tropic.X.D.good _ _ q47 _ _ _ q57 (Tropic.X.D.doneNeg _ _ _ _ _ q116 q57 q100) :); have q119 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q117 q118) q62 q100 :);
                                   have q120 := (Tropic.Step.sign_zero q4 q47 (trop_hnatCast (Clock.q c ^ 5 :)) q119 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q66 q120 :) :);
                                   have q123 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q66 :); have q126 := (Tropic.Mag.weak _ _ _ q5 _ _ q124 _ _ q125 r q123 (Tropic.Mag.rootMark q4 q5) :);
                                   have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q126) _ (@Tropic.Mag.plus q4 _ q5 _ q77 _ (@Tropic.Mag.weak q4 _ q5 q5 q35 _ (@Tropic.spot_intro q4 _ 5 q35 31 rfl rfl) _ _ q124
                                   (Classical.byContradiction q122) q66 (Tropic.Mag.rootMark q4 q5))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q68 _ _ q128 q31 q18 _ (Tropic.Mag.plus _ _ _ _ q43 _ q127) q129 :);
                                   (Tropic.Mag.finish _ _ q130 :)
                                 exact Classical.byContradiction q131)
  obtain ⟨h,hb,f,g⟩ : ∃ h : ℕˢ, h ≤ c.L * 5 ∧ n ≤ size b h ∧ size b h ≤ 2*n + b := by
    unfold Clock.q at r5
    generalize c.L = L at *
    (suffices q0 : ∀ (x14 : ℕ), ∀ (x15 : ℕ), (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) ((Nat.cast (nat_lit 2) ^ x15) ^ OfNat.ofNat (nat_lit 5))) → ∀ {x17 : ℕ}, (@LE.le ℕ _ (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1) x17) → @Exists ℕ (fun (h : ℕ) => @And (h ≤ x15 * Nat.cast (nat_lit 5)) (@And (@LE.le ℕ _ x14 (@HMul.hMul ℕ ℕ ℕ _ x17 (@HSub.hSub ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) ^ h) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1)))) (@LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _ x17 (@HSub.hSub ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) ^ h) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Nat.cast (nat_lit 2) * x14 + x17)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HAdd.hAdd (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n) (OfNat.ofNat (nat_lit 1))) (fixed ℕ)) := @instAddHy._proof_1 ℕ instAddNat n (OfNat.ofNat
          (nat_lit 1))
        have q10 : (Nat.AtLeastTwo (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1))) := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc (OfNat.ofNat (nat_lit 0)))
        have q11 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => HPow.hPow (α := ℕ) ρ.2 (OfNat.ofNat (nat_lit 5))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
          (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) ^ L)) (fixed ℕ) :) := @instNPowHy._proof_1 ℕ Monoid.toNPow (OfNat.ofNat (nat_lit 5)) ((OfNat.ofNat (nat_lit 2) ^ L : (NSA.Obj.El (fixed ℕ))) :)
        have q12 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HPow.hPow (α := ℕ) (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2))) L)
          (fixed ℕ)) := @instPowHy._proof_1 ℕ ℕ NPow.toPow (OfNat.ofNat (nat_lit 2)) L
        have q32 : (Nat.AtLeastTwo (OfNat.ofNat (nat_lit 3) + OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1))) := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc (OfNat.ofNat (nat_lit 3)))
        have q33 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HMul.hMul (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty L) (OfNat.ofNat (nat_lit 5))) (fixed ℕ)) := @instMulHy._proof_1 ℕ instMulNat L (OfNat.ofNat
          (nat_lit 5))
        have q51 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HAdd.hAdd (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) * n)) b) (fixed ℕ)) := @instAddHy._proof_1 ℕ instAddNat (OfNat.ofNat
          (nat_lit 2) * n) b
        have q52 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HMul.hMul (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2))) n) (fixed ℕ)) := @instMulHy._proof_1 ℕ instMulNat (OfNat.ofNat
          (nat_lit 2)) n
        have q73 : (∀ (q1 : ShelfModel.Stage), Transfer.Need q1 (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (std ℕ) L) (std ℕ) n) (∃ x ≤ L * OfNat.ofNat
          (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := fun (q1 : ShelfModel.Stage) =>
          have q71 : (∀ (q2 : ShelfModel.Sample → ℕ), Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) n q2 → Transfer.Need q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (std ℕ) L) (∃ x ≤ L * OfNat.ofNat
            (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) n q2) =>
          have q7 : (Transfer.Prog.Models q1 (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) ()
            (q2 i)) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q8 : (Transfer.Prog.Models q1 (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty n) (OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 i)) (OfNat.ofNat
            (nat_lit 1))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ (OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)) q7 (@Transfer.tr_std q1 ℕ (OfNat.ofNat
          (nat_lit 1))) :); have q9 : (Transfer.Prog.Models q1 (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (n + OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) =>
                              Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 i + OfNat.ofNat (nat_lit 1))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ (n + OfNat.ofNat (nat_lit 1)) _ (fun
          (i : ShelfModel.Sample) => q2 i + OfNat.ofNat (nat_lit 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q8) :);
          have q69 : (∀ (q4 : ShelfModel.Sample → ℕ), Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) L q4 → Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (∃ x ≤ L * OfNat.ofNat
            (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) L q4) =>
          have q13 : (Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HPow.hPow (α := ℕ)
            (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2))) L)
            (fixed ℕ) q12) fun (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (β := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2))) (q4 i)).1.2 (Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2))) (q4 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _ q12 _ (@Transfer.Prog.models_push q1 _ _ _ _ L _ q4
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :);
          have q14 : (Transfer.Prog.Models q1 (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) ^ L)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) () (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 i)) :) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ ((OfNat.ofNat (nat_lit 2) ^ L : (NSA.Obj.El (fixed ℕ))) :) _ (fun
          (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 i)) (@Transfer.Prog.models_empty q1) q13 :);
          have q15 : (Transfer.Prog.Models q1 (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty (n + OfNat.ofNat (nat_lit 1))) ((OfNat.ofNat (nat_lit 2) ^ L) ^ OfNat.ofNat (nat_lit 5))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) () (q2 i + OfNat.ofNat (nat_lit 1))) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 i) ^ OfNat.ofNat (nat_lit 5)) :) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _
          (((OfNat.ofNat (nat_lit 2) ^ L) ^ OfNat.ofNat (nat_lit 5) : (NSA.Obj.El (fixed ℕ))) :) _ (fun (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 i) ^ OfNat.ofNat (nat_lit 5) :) q9
          (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q16 : (Transfer.Tr q1 (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd
                                                             (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ)
                                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (n + OfNat.ofNat (nat_lit 1))) ((OfNat.ofNat (nat_lit 2) ^ L) ^ OfNat.ofNat (nat_lit 5))))
                                                             fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                             (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 i + OfNat.ofNat (nat_lit 1))) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 i) ^ OfNat.ofNat
                                                             (nat_lit 5)))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) ()
                                                             (q2 i + OfNat.ofNat (nat_lit 1))) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 i) ^ OfNat.ofNat (nat_lit 5))) : ℕ) :) := (Transfer.Prog.tr_readProp _ (fun
          (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => LE.le (α := ℕ) ρ.1.2 ρ.2) _ _ q15 :); have q68 : (∀ (q17 : Reidx q1), (∀ (i : ShelfModel.Sample), q2 (q17.run i) + OfNat.ofNat (nat_lit 1) ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4
                                                                                         (q17.run i)) ^ OfNat.ofNat (nat_lit 5)) → Transfer.Need q17.stage (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (∃ x ≤ L * OfNat.ofNat
                                                                                         (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b) :) := (fun (q17 : Reidx q1) (q18 : (∀ (i : ShelfModel.Sample), q2
          (q17.run i) + OfNat.ofNat (nat_lit 1) ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q4 (q17.run i)) ^ OfNat.ofNat (nat_lit 5) :)) =>
          have q21 : (Rep q17.stage (α := fun (x : ShelfModel.Sample) => ℕ) (std (OfNat.ofNat (nat_lit 1))) fun (x : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)) := (@Transfer.tr_std q17.stage ℕ (OfNat.ofNat (nat_lit 1)) :);
          have q22 : (Transfer.Prog.Models q17.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℕ) () (OfNat.ofNat (nat_lit 1))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ (OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1))
          (@Transfer.Prog.models_empty q17.stage) q21 :); have q66 : (∀ (q19 : ShelfModel.Sample → ℕ), Rep q17.stage (α := fun (i : ShelfModel.Sample) => ℕ) b q19 → Transfer.Need q17.stage ShelfModel.Stage.first (∃ x ≤ L * OfNat.ofNat
                                                            (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage (α := fun (i : ShelfModel.Sample) =>
          ℕ) b q19) => have q23 : (Transfer.Prog.Models q17.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun
                         (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 1))) b) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) ()
                         (OfNat.ofNat (nat_lit 1))) (q19 i)) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ b _ q19 q22 q20 :);
          have q24 : (Transfer.Tr q17.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty
            (OfNat.ofNat (nat_lit 1))) b)) fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (OfNat.ofNat (nat_lit 1))) (q19 i))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) () (OfNat.ofNat (nat_lit 1))) (q19 i)) : ℕ)) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => LE.le (α := ℕ) ρ.1.2 ρ.2) _ _ q23 :);
          have q65 : (∀ (q25 : Reidx q17.stage), (∀ (i : ShelfModel.Sample), OfNat.ofNat (nat_lit 1) ≤ q19 (q25.run i)) → Transfer.Need q25.stage ShelfModel.Stage.first (∃ x ≤ L * OfNat.ofNat
            (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := (fun (q25 : Reidx q17.stage) (q26 : ∀ (i : ShelfModel.Sample), OfNat.ofNat (nat_lit 1) ≤ q19 (q25.run i)) =>
          have q60 : (∀ (q27 : NSA.Obj.El (fixed ℕ)) (q28 : Reidx q25.stage) (q29 : ShelfModel.Sample → ℕ), Rep q28.stage (α := fun (i : ShelfModel.Sample) => ℕ) q27 q29 → Transfer.Tr q28.stage (Transfer.Prog.readProp
            ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ))
            (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q27) (L * OfNat.ofNat
            (nat_lit 5))) ∧ Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n)
            (size b q27)) ∧ Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (size b q27))
            (OfNat.ofNat (nat_lit 2) * n + b))) fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
            ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run (q28.run i))) * Nat.cast (nat_lit 5)))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run (q28.run i))) * Nat.cast (nat_lit 5))) : ℕ) ∧ LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run (q28.run i))))) (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast
            (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1))))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run
            (q28.run i))))) (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) : ℕ) ∧ LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat
            (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))) + q19 (q25.run (q28.run i))))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))) + q19 (q25.run
            (q28.run i)))) : ℕ)) := (fun (q27 : NSA.Obj.El (fixed ℕ)) (q28 : Reidx q25.stage) (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q28.stage (α := fun (i : ShelfModel.Sample) => ℕ) q27 q29) =>
          have q31 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q27) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) () (q29 i)) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q27 _ q29 (@Transfer.Prog.models_empty q28.stage) q30 :);
          have q34 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty L) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) () (q4 (q17.run (q25.run (q28.run i))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ L _ (fun (i : ShelfModel.Sample) => q4 (q17.run (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q5 q17) q25) q28) :); have q35 : (Rep q28.stage (I := fixed ℕ) (α := fun (x : ShelfModel.Sample) => ℕ) (std (Nat.cast (nat_lit 5))) fun (x : ShelfModel.Sample) => Nat.cast
                                                                   (nat_lit 5)) := (@Transfer.tr_std q28.stage ℕ (Nat.cast (nat_lit 5)) :);
          have q36 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty L) (OfNat.ofNat (nat_lit 5))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q4 (q17.run (q25.run (q28.run i)))))
            (Nat.cast (nat_lit 5))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ (OfNat.ofNat (nat_lit 5)) _ (fun (i : ShelfModel.Sample) => Nat.cast (nat_lit 5)) q34 q35 :);
          have q37 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q27) (L * OfNat.ofNat (nat_lit 5))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run
            (q28.run i))) * Nat.cast (nat_lit 5))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ (L * OfNat.ofNat (nat_lit 5)) _ (fun (i : ShelfModel.Sample) => q4 (q17.run (q25.run
          (q28.run i))) * Nat.cast (nat_lit 5)) q31 (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q36) :); have q38 : (Transfer.Tr q28.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst
                                                                                                       (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ))
                                                                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun
                                                                                                       (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q27) (L * OfNat.ofNat (nat_lit 5)))) fun (i : ShelfModel.Sample) => LE.le (α := ℕ)
                                                                                                       (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                                                                       (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run (q28.run i))) * Nat.cast
                                                                                                       (nat_lit 5)))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk
                                                                                                       (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run (q28.run i))) * Nat.cast
                                                                                                       (nat_lit 5))) : ℕ)) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => LE.le (α := ℕ) ρ.1.2 ρ.2) _ _ q37 :);
          have q39 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) () (q2 (q17.run (q25.run (q28.run i))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ n _ (fun (i : ShelfModel.Sample) => q2 (q17.run (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage)
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q25) q28) :); have q40 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HMul.hMul
                                                                   (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
                                                                   (fixed ℕ) Transfer.Prog.empty b) (OfNat.ofNat (nat_lit 2) ^ q27 - OfNat.ofNat (nat_lit 1))) (fixed ℕ) :) := (@instMulHy._proof_1 ℕ instMulNat b ((OfNat.ofNat
          (nat_lit 2) ^ q27 - OfNat.ofNat (nat_lit 1) : (NSA.Obj.El (fixed ℕ))) :) :); have q41 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
                                                                                         (fixed ℕ) Transfer.Prog.empty b) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run
                                                                                         (q28.run i)))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ b _ (fun (i : ShelfModel.Sample) => q19 (q25.run (q28.run i)))
          (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q20 q25) q28) :);
          have q42 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HSub.hSub (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) ^ q27)) (OfNat.ofNat (nat_lit 1)))
            (fixed ℕ) :) := (@instSubHy._proof_1 ℕ instSubNat ((OfNat.ofNat (nat_lit 2) ^ q27 : (NSA.Obj.El (fixed ℕ))) :) (OfNat.ofNat (nat_lit 1)) :);
          have q43 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HPow.hPow (α := ℕ) (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push
            ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2))) q27)
            (fixed ℕ)) := (@instPowHy._proof_1 ℕ ℕ NPow.toPow (OfNat.ofNat (nat_lit 2)) q27 :);
          have q44 : (Rep q28.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HPow.hPow (α := ℕ)
            (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2))) q27)
            (fixed ℕ) q43) fun (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (β := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2))) (q29 i)).1.2 (Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2))) (q29 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _ q43 _ (@Transfer.Prog.models_push _ _ _ _ _ q27 _ q29
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std _ ℕ _)) q30) :);
          have q45 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) ^ q27)) fun (i : ShelfModel.Sample) => Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℕ) () (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i)) :) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ ((OfNat.ofNat (nat_lit 2) ^ q27 : (NSA.Obj.El (fixed ℕ))) :) _ (fun
          (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i)) (@Transfer.Prog.models_empty q28.stage) q44 :);
          have q46 : (Rep q28.stage (α := fun (x : ShelfModel.Sample) => ℕ) (std (OfNat.ofNat (nat_lit 1))) fun (x : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)) := (@Transfer.tr_std q28.stage ℕ (OfNat.ofNat (nat_lit 1)) :);
          have q47 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) ^ q27)) (OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (HPow.hPow
            (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i))) (OfNat.ofNat (nat_lit 1)) :) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ (OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) => OfNat.ofNat
          (nat_lit 1)) q45 q46 :); have q48 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun
                                     (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty b) (OfNat.ofNat (nat_lit 2) ^ q27 - OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
                                     (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)))) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)) :) := (Transfer.Prog.models_push _ (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ ((OfNat.ofNat (nat_lit 2) ^ q27 - OfNat.ofNat (nat_lit 1) : (NSA.Obj.El (fixed ℕ))) :) _ (fun (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat
          (nat_lit 1)) q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q47) :); have q49 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
                                                                              (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n) (size b q27)) fun (i : ShelfModel.Sample) => Sigma.mk
                                                                              (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run (q28.run i))))) (q19 (q25.run
                                                                              (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) =>
          ℕ) (fixed ℕ) _ (size b q27) _ (fun (i : ShelfModel.Sample) => q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1))) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q48) :);
          have q50 : (Transfer.Tr q28.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n)
            (size b q27))) fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run (q28.run i))))) (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1))))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
            ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run (q28.run i))))) (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2))
            (q29 i) - OfNat.ofNat (nat_lit 1)))) : ℕ)) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => LE.le (α := ℕ) ρ.1.2 ρ.2) _ _ q49 :);
          have q53 : (Rep q28.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HMul.hMul
            (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2))) n)
            (fixed ℕ) q52) fun (i : ShelfModel.Sample) => HMul.hMul (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2))) (q2 (q17.run (q25.run (q28.run i))))).1.2
            (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2))) (q2 (q17.run (q25.run (q28.run i))))).2) := (Transfer.Prog.rep_read _ _ _ _ _ q52 _
          (@Transfer.Prog.models_push _ _ _ _ _ n _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q25) q28)) :);
          have q54 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) * n)) fun (i : ShelfModel.Sample) => Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ (OfNat.ofNat (nat_lit 2) * n) _ (fun
          (i : ShelfModel.Sample) => Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q53 :);
          have q55 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty (OfNat.ofNat (nat_lit 2) * n)) b) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (Nat.cast (nat_lit 2) * q2 (q17.run
            (q25.run (q28.run i))))) (q19 (q25.run (q28.run i)))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ b _ (fun (i : ShelfModel.Sample) => q19 (q25.run (q28.run i))) q54 (Rep.reidx
          (Rep.reidx q20 q25) q28) :); have q56 : (Transfer.Prog.Models q28.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (size b q27)) fun (i : ShelfModel.Sample) =>
                                         Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) := (Transfer.Prog.models_push _ (fun
          (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ (size b q27) _ (fun (i : ShelfModel.Sample) => q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1))) (@Transfer.Prog.models_empty q28.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q48) :); have q57 : (Transfer.Prog.Models q28.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ)
                                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (size b q27)) (OfNat.ofNat (nat_lit 2) * n + b)) fun (i : ShelfModel.Sample) => Sigma.mk
                                                             (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2))
                                                             (q29 i) - OfNat.ofNat (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))) + q19 (q25.run (q28.run i)))) := (Transfer.Prog.models_push _ (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ (OfNat.ofNat (nat_lit 2) * n + b) _ (fun (i : ShelfModel.Sample) => Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))) + q19 (q25.run (q28.run i))) q56
          (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q55) :); have q58 : (Transfer.Tr q28.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) =>
                                                             ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ)
                                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (size b q27)) (OfNat.ofNat (nat_lit 2) * n + b))) fun (i : ShelfModel.Sample) => LE.le
                                                             (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                             (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run
                                                             (q28.run i))) + q19 (q25.run (q28.run i))))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                             (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run
                                                             (q28.run i))) + q19 (q25.run (q28.run i)))) : ℕ)) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => LE.le (α := ℕ) ρ.1.2 ρ.2) _ _ q57 :);
          have q59 : (Transfer.Tr q28.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q27)
            (L * OfNat.ofNat (nat_lit 5))) ∧ Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty n)
            (size b q27)) ∧ Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ).snd (β := fun (x : PUnit.{1}) => ℕ) ≤ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (size b q27))
            (OfNat.ofNat (nat_lit 2) * n + b))) fun (i : ShelfModel.Sample) => LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
            ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run (q28.run i))) * Nat.cast (nat_lit 5)))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q29 i)) (q4 (q17.run (q25.run (q28.run i))) * Nat.cast (nat_lit 5))) : ℕ) ∧ LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run (q28.run i))))) (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast
            (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1))))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q17.run (q25.run
            (q28.run i))))) (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) : ℕ) ∧ LE.le (α := ℕ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat
            (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))) + q19 (q25.run (q28.run i))))) : ℕ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℕ) () (q19 (q25.run (q28.run i)) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (q29 i) - OfNat.ofNat (nat_lit 1)))) (Nat.cast (nat_lit 2) * q2 (q17.run (q25.run (q28.run i))) + q19 (q25.run
            (q28.run i)))) : ℕ)) := (Transfer.tr_and _ _ _ _ q38 (Transfer.tr_and _ _ _ _ q50 q58) :); (q59 :) :);
          have q61 : (Transfer.Tr q25.stage (∃ x ≤ L * OfNat.ofNat (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b) fun (i : ShelfModel.Sample) => ∃ y ≤ q4 (q17.run (q25.run i)) * Nat.cast (nat_lit 5), q2 (q17.run
            (q25.run i)) ≤ q19 (q25.run i) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) y - OfNat.ofNat (nat_lit 1)) ∧ q19 (q25.run i) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) y - OfNat.ofNat (nat_lit 1)) ≤ Nat.cast (nat_lit 2) * q2
            (q17.run (q25.run i)) + q19 (q25.run i)) := (Transfer.tr_ex _ _ (fun (h : NSA.Obj.El (fixed ℕ)) => h ≤ L * OfNat.ofNat (nat_lit 5) ∧ n ≤ size b h ∧ size b h ≤ OfNat.ofNat (nat_lit 2) * n + b) (fun (i : ShelfModel.Sample)
          (h : ℕ) => h ≤ q4 (q17.run (q25.run i)) * Nat.cast (nat_lit 5) ∧ q2 (q17.run (q25.run i)) ≤ q19 (q25.run i) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) h - OfNat.ofNat (nat_lit 1)) ∧ q19 (q25.run i) * (HPow.hPow (α := ℕ)
          (Nat.cast (nat_lit 2)) h - OfNat.ofNat (nat_lit 1)) ≤ Nat.cast (nat_lit 2) * q2 (q17.run (q25.run i)) + q19 (q25.run i)) (@Transfer.tr_std q25.stage Type ℕ) q60 :);
          have q63 : (∀ (q62 : ShelfModel.Sample), ∃ h ≤ q4 (q17.run (q25.run q62)) * Nat.cast (nat_lit 5), q2 (q17.run (q25.run q62)) ≤ q19 (q25.run q62) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) h - OfNat.ofNat (nat_lit 1)) ∧ q19
            (q25.run q62) * (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) h - OfNat.ofNat (nat_lit 1)) ≤ Nat.cast (nat_lit 2) * q2 (q17.run (q25.run q62)) + q19 (q25.run q62)) := (fun (q62 : ShelfModel.Sample) => q0 _ _ (q18 (q25.run q62))
          (q26 q62) :); have q64 : (Transfer.Need q25.stage ShelfModel.Stage.first (∃ x ≤ L * OfNat.ofNat (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := (Transfer.doneBase q25.stage _
          (Transfer.finish _ _ q61 q63) :); (q64 :) :); (Transfer.dischargeProof _ _ _ p _ q24 q65 :) :);
          have q67 : (Transfer.Need q17.stage (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (∃ x ≤ L * OfNat.ofNat (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat (nat_lit 2) * n + b)) := (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q17.stage Type ℕ) q66 :); (q67 :) :); (Transfer.dischargeProof _ _ _ r5 _ q16 q68 :) :);
          have q70 : (Transfer.Need q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (std ℕ) L) (∃ x ≤ L * OfNat.ofNat (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat
            (nat_lit 2) * n + b)) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :); (q70 :) :);
          have q72 : (Transfer.Need q1 (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) b) (std ℕ) L) (std ℕ) n) (∃ x ≤ L * OfNat.ofNat (nat_lit 5), n ≤ size b x ∧ size b x ≤ OfNat.ofNat
            (nat_lit 2) * n + b)) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :); (q72 :)
        exact Transfer.doneClose _ _ q73); clear b choose x p ub n e r L r5; intro n L r5 b p)
    push_cast at r5 ⊢
    have endp : n ≤ b * (2^(L*5)-1) := by
      apply le_trans _ (Nat.le_mul_of_pos_left _ p)
      rw [pow_mul]; omega
    have ex : ∃ i, n ≤ b * (2^i - 1) := ⟨_,endp⟩
    refine ⟨Nat.find ex,Nat.find_min' ex endp,Nat.find_spec ex,?_⟩
    cases e : Nat.find ex with
    | zero => simp
    | succ i =>
      have : b * (2^i - 1) < n := not_le.mp (Nat.find_min ex (m:=i) (by omega))
      rw [show 2^(i+1)-1=2*(2^i-1)+1 by rw [pow_succ]; have : 0 < 2^i := pow_pos (by decide) _; omega]
      nlinarith
  refine ⟨h, by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q3 : (Hy ℝ) := hnatCast h
                 let q4 : (Hy ℝ) := hnatCast c.L
                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                 have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                 let q8 : (Hy ℝ) := hnatCast 5
                 have q9 := Tropic.Op.aliasEq q6 q8 5 (@Cash.NSARules.nat_num _ q7)
                 have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                 have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q10 rfl
                 let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨5, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                 have q13 := Tropic.X.NF.scale q6 (Tropic.Step.one q6) 5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q12 0 5 4 0 rfl (Tropic.Op.castRow q6 5)
                   (Tropic.X.NF.one q6) q11
                 have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q10 rfl
                 have q15 := Tropic.X.NF.scale q6 5 q8 q12 q12 0 1 0 0 rfl q9 q13 q14
                 let q16 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                 have q17 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q16
                 have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q17 rfl
                 let q19 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨5, 0, 0⟩) q16
                 have q20 := Tropic.X.NF.mul q6 q4 q8 (q4 * q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q16) q12 q19 rfl (Tropic.X.NF.atom q6 q4) q15 q18
                 have q21 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q16
                 have q22 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q21 rfl
                 have q23 := Tropic.X.NF.scale q6 (q4 * q8) (hnatCast (c.L * 5)) q19 q19 0 1 0 0 rfl (@Tropic.Op.aliasEq q6 _ _ (@Cash.NSARules.nat_mul _ _)) q20 q22
                 have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q16 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                 have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                   (Tropic.X.NF.setup q6))))
                 have q26 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q24 q25
                 have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 (hnatCast (c.L * 5))) (Tropic.X.NF.atom q6 q3) q23 q26
                 have q28 := Tropic.X.Map.weak q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal h (c.L * 5)
                 have q29 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (hnatCast (c.L * 5)))) q28 hb
                 have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q31 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                 have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q24 q30 q31
                 have q33 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q27 q29) q32
                 have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q21 rfl
                 have q36 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                   (Tropic.X.NF.setup q6))))
                 have q37 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q24 q36
                 have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q43 := fun (q1 : ¬Grow 2 q3 q4) => have q35 := (Tropic.X.D.small q6 true q3 true q4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q16) (Tropic.X.NF.atom q6 q4) q1 :);
                   have q38 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q35 q34) q33 q37 :); have q40 := (Tropic.X.D.doneNeg _ _ _ _ _ q38 (Tropic.X.NF.atom q6 q3) q39 :); have q41 := (Tropic.Step.sign_zero q6 q3
                   (Cash.NSARules.nat_nonneg h) q40 :); (Tropic.Step.cmp_z q6 (Tropic.Step.two q6) q3 q4 q1 q41 :)
                 exact Classical.byContradiction q43), ?_, (bits x h).onto e f⟩
  intro i l
  exact ⟨_,bits x _, by (set_option backward.isDefEq.respectTransparency false in
                         let q2 : (Hy ℝ) := hnatCast (size b i)
                         let q3 : (Hy ℝ) := hnatCast (Clock.q c)
                         let q4 := q3 ^ 4
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 : (Hy ℝ) := hnatCast c.L
                         let q8 := Tropic.Step.one q6
                         have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q8) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                         have q10 := Tropic.Step.prod_nz q6 q3 q3 (Tropic.Op.pow q6 q3 2) (Tropic.Op.powTwo q6 q3) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Step.cmp_z _ _ _ _ q9)
                         have q11 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q6 q3 2 2) q10 q10
                         let q13 := Tropic.Step.two q6
                         have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                         let q17 : (Hy ℝ) := hnatCast 5
                         have q18 := Tropic.Op.aliasEq q6 q17 5 (@Cash.NSARules.nat_num _ q16)
                         have q19 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                         have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q19 rfl
                         let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨5, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                         have q22 := Tropic.X.NF.scale q6 q8 5 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q21 0 5 4 0 rfl (Tropic.Op.castRow q6 5) (Tropic.X.NF.one q6) q20
                         have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q19 rfl
                         have q24 := Tropic.X.NF.scale q6 5 q17 q21 q21 0 1 0 0 rfl q18 q22 q23
                         let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                         have q26 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q25
                         have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) q26 rfl
                         let q28 := q7 * q17
                         have q29 := Tropic.X.NF.mul q6 q7 q17 q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q25) q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨5, 0, 0⟩) q25) rfl (Tropic.X.NF.atom q6 q7) q24 q27
                         have q34 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q25
                         have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 4⟩) (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                         have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q7 q8) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                         have q40 := fun (q15 : ¬Tropic.Cmp q6 q13 q17 q8) => have q30 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q6) q15 :); have q31 := (Tropic.X.D.donePos _ _ _ _
                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q30 q20) q24 :); have q32 := (Tropic.Step.prod_sign q6 q7 q17 q28 rfl false true (Cash.NSARules.nat_nonneg c.L) (Tropic.Step.of_zero q6 q17 true q31) :);
                           have q33 := (Tropic.X.D.good q6 true q7 true q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨5, 0, 0⟩) q25) q29 q32 :); have q37 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q33 q35)
                           (Tropic.X.NF.atom q6 q7) q36 :); have q38 := (Tropic.Step.sign_zero q6 q7 (Cash.NSARules.nat_nonneg c.L) q37 :); (Tropic.Step.cmp_z _ _ _ _ q39 q38 :)
                         have q46 := fun (q41 : Tropic.Good q6 false false q17) => have q42 := (Tropic.Step.prod_sign q6 q7 q17 q28 rfl false true (Cash.NSARules.nat_nonneg c.L) (Tropic.Step.of_zero q6 q17 true q41) :);
                           have q43 := (Tropic.X.D.good q6 true q7 true q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨5, 0, 0⟩) q25) q29 q42 :); have q44 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q43 q35)
                           (Tropic.X.NF.atom q6 q7) q36 :); have q45 := (Tropic.Step.sign_zero q6 q7 (Cash.NSARules.nat_nonneg c.L) q44 :); (Tropic.Step.cmp_z _ _ _ _ q39 q45 :)
                         have q47 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q46
                         have q48 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 5 (Tropic.Step.cost q6 q7) 23 rfl rfl
                         let q49 := Tropic.Mag.join q6 q13 q7
                         have q50 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q49)
                         have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q49)
                         have q52 := Tropic.Mag.weak _ _ _ q13 _ _ (@Tropic.spot_intro q6 _ 4 q7 23 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q39) q51
                         have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q48 q50) _ q52
                         have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 3 q8 23 rfl rfl))) _ q53
                         have q55 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 3 q8 23 rfl rfl
                         have q56 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 4 q7 23 rfl rfl
                         have q57 := Tropic.checked q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) 23 rfl rfl
                         have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _ q56 q39 q47 _ q54 q57
                         have q59 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 6 q3 23 rfl rfl
                         have q60 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 7 (Tropic.Op.pow q6 q3 2) 23 rfl rfl
                         have q61 := Tropic.Mag.ofMul _ _ _ _ q59 _ _ q59 _ _ q60 (Tropic.Op.powTwo q6 q3) q10
                         have q62 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q61)
                         have q63 := Tropic.Mag.ofUnit _ _ q49 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofMul q6 _ _ _ q60 _ _ q60 q4 _ (@Tropic.spot_intro q6 _ 0 q4 23 rfl rfl) (Tropic.Op.powSplit q6 q3 2 2) q11))
                         have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q62 2) _ q63
                         have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q49 _ (@Tropic.Mag.ofUnit q6 _ q49 _ (@Tropic.Mag.ofOne q6 _ _ q55)) 3) _ q64
                         have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                           (⟨1, 0, 0⟩) rfl
                         have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6))))
                         have q74 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q72 q73
                         have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 (hnatCast (size b h))) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 (hnatCast (size b h))) q74
                         have q76 := Tropic.X.Map.weak q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (size b i) (size b h)
                         have q77 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (hnatCast (size b h)))) q76 (@size_mono b _ _ l)
                         have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                         have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q72 q78 q79
                         have q81 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q75 q77) q80
                         have q82 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6))))
                         have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6)
                           (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6))))
                         have q84 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q82 q83
                         have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                         have q88 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q87
                         have q89 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q86 q88
                         have q90 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (hnatCast b) q3) (Tropic.X.NF.atom q6 (hnatCast b)) (Tropic.X.NF.atom q6 q3) q89
                         have q91 := Tropic.X.Map.weak q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal b (Clock.q c)
                         have q92 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (hnatCast b) q3)) q91 ub
                         have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q86 q93 q79
                         have q95 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q90 q92) q94
                         let q96 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                         have q98 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q96
                         have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q98 rfl
                         have q100 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q101 := Tropic.Op.subRow q6 (hnatCast (size b h)) (hnatCast (2 * n + b))
                         let q102 : (Hy ℝ) := hnatCast (2 * n)
                         let q103 : (Hy ℝ) := hnatCast 2 * hnatCast n
                         have q104 := Tropic.Op.aliasEq q6 q102 q103 (Cash.NSARules.nat_mul 2 n)
                         have q105 := Tropic.Op.aliasEq q6 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ q100)
                         have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
                         let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                         have q108 := Tropic.X.NF.scale q6 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q107 0 2 1 0 rfl (Tropic.Op.castRow q6 2) (Tropic.X.NF.one q6) q106
                         have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
                         have q110 := Tropic.X.NF.scale q6 2 (hnatCast 2) q107 q107 0 1 0 0 rfl q105 q108 q109
                         have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q98 rfl
                         let q112 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q96
                         have q113 := Tropic.X.NF.mul q6 (hnatCast 2) (hnatCast n) q103 q107 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q96) q112 rfl q110 (Tropic.X.NF.atom q6 (hnatCast n)) q111
                         have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q98 rfl
                         have q115 := Tropic.X.NF.scale q6 q103 q102 q112 q112 0 1 0 0 rfl q104 q113 q114
                         have q116 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q112 q87
                         let q117 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q87 q112
                         have q118 := Tropic.X.NF.add q6 q102 (hnatCast b) (q102 + hnatCast b) q112 q87 q117 rfl q115 (Tropic.X.NF.atom q6 (hnatCast b)) q116
                         have q119 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                         have q120 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                         have q121 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q87 q112
                         have q122 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q120 q114 q121
                         have q123 := Tropic.X.NF.scale q6 (q102 + hnatCast b) (hnatCast (2 * n + b)) q117 q117 0 1 0 0 rfl (@Tropic.Op.aliasEq q6 _ _ (@Cash.NSARules.nat_add _ b)) q118 q122
                         have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q126 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q124 q125 q79
                         have q127 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (size b h)) (nat_lit 1)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                         have q128 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q126 q127
                         have q129 := Tropic.X.NF.sub _ _ _ _ _ _ _ q101 (Tropic.X.NF.atom q6 (hnatCast (size b h))) q123 q128
                         have q130 := Tropic.X.Map.weak q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (size b h) (2 * n + b)
                         have q131 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (hnatCast (size b h)) (hnatCast (2 * n + b)))) q130 g
                         have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                           (⟨0, 1, 0⟩) rfl
                         have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q132 q126 q79
                         have q134 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q129 q131) q133
                         have q135 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q87
                         have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q125 q135
                         have q137 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps
                           (Hy ℝ) (Tropic.X.NF.setup q6)))) q87
                         have q138 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q136 q137
                         have q140 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6))))
                         have q141 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6)
                           (hnatCast (size b h)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
                         have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q140 q124 q141
                         have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q132 q86 q79
                         have q144 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q6))))
                         have q145 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q143 q144
                         have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q152 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 2 (hnatCast n) 23 rfl rfl
                         have q153 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 0 q4 23 rfl rfl
                         have q156 := Tropic.spot_intro q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) 1 q2 23 rfl rfl
                         have q157 := Tropic.checked q6 ({ base := 23, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q4) fun h => q2) (Tropic.fork q6 2 (fun h => hnatCast n) fun h => q8)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 6 (fun h => q3) fun h => Tropic.Op.pow q6 q3 2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                         have q159 := fun (q1 : ¬Grow 2 q2 q4) => have q69 := (fun (q14 : Tropic.Cmp q6 q13 q2 q3) => have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ q49 q13 q4 _ (@Tropic.spot_intro q6 _ 0 q4 23 rfl rfl) q2 _
                           (@Tropic.spot_intro q6 _ 1 q2 23 rfl rfl) q1 q11) _ (@Tropic.Mag.plus q6 _ q49 _ (@Tropic.Mag.times q6 _ q49 _ (@Tropic.Mag.strong q6 _ q49 q7 q8 _ q55 q3 _ q59 q9 q47) 2) _ (@Tropic.Mag.weak q6 _ q49 q13 q2 _
                           (@Tropic.spot_intro q6 _ 1 q2 23 rfl rfl) q3 _ q59 q14 (@Tropic.Step.cmp_z q6 q13 q2 q4 q1) q51)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q55 _ _ (@Tropic.spot_intro q6 _ 6 q3 23 rfl rfl) q9 q47 _
                           (Tropic.Mag.plus _ _ _ _ q65 _ q66) (@Tropic.checked q6 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q67) :) :); have q70 := (Tropic.X.D.small q6 true q2 true q3 (@Cash.Proof.leaf
                           (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q3) q69 :);
                           have q85 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q70 q71) q81 q84 :); have q150 := (fun (q12 : ¬Tropic.Cmp q6 q13 q2 (hnatCast n)) => have q97 := (Tropic.X.D.small q6 true q2 true (hnatCast n)
                           (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q96) (Tropic.X.NF.atom q6 (hnatCast n)) q12 :); have q139 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q97 q99) q134 q138 :);
                           have q146 := (Tropic.X.D.plus _ _ _ _ _ _ q85 (Tropic.X.D.plus _ _ _ _ _ _ q95 q139 q142) q145 :); have q148 := (Tropic.X.D.doneNeg _ _ _ _ _ q146 (Tropic.X.NF.atom q6 q2) q147 :);
                           have q149 := (Tropic.Step.sign_zero q6 q2 (Cash.NSARules.nat_nonneg (size b i)) q148 :); (Tropic.Step.cmp_z q6 q13 q2 q4 q1 q149 :) :); have q151 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150)
                           (Tropic.Step.cmp_z q6 q13 q2 q4 q1) :); have q154 := (Tropic.Mag.weak _ _ _ q13 _ _ q152 _ _ q153 r q151 (Tropic.Mag.rootMark q6 q13) :); have q155 := (Tropic.Mag.plus _ _ _ _ q154 _
                           (@Tropic.Mag.weak q6 _ q13 q13 q2 _ (@Tropic.spot_intro q6 _ 1 q2 23 rfl rfl) _ _ q152 (Classical.byContradiction q150) (Tropic.Step.cmp_z q6 q13 q2 q4 q1) (Tropic.Mag.rootMark q6 q13)) :);
                           have q158 := (Tropic.Mag.forceOut _ _ _ q13 _ _ q153 _ _ q156 q1 q11 _ q155 q157 :); (Tropic.Mag.finish _ _ q158 :)
                         exact Classical.byContradiction q159)⟩

end Zig

open Zig

set_option maxHeartbeats 4000000 in
/-- Grow sites by the powered tile tower; height to cover a slim space
is logarithmic and powered tile move randomness fits in original cloud size. -/
theorem Port.supply [c.Fast] (port : Port c V) (vol : V.dim ≼ₐ[c.d] 1) :
    Supply c V := by
  obtain ⟨U,J,tU,tJ,nU,nJ,b,t,bl,bu,r,bU,bJ,z,ex⟩ := port
  change Bits U b at bU
  change Bits J t at bJ
  have x : Tiny c U := ⟨_,bU, by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := Tropic.Op.subRow q3 (hnatCast b) (hnatCast (Clock.q c))
                                  have q5 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                    (⟨1, 0, 0⟩) rfl
                                  have q6 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps
                                    (Hy ℝ) (Tropic.X.NF.setup q3))))
                                  have q7 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q5 q6
                                  have q8 := Tropic.X.NF.sub _ _ _ _ _ _ _ q4 (Tropic.X.NF.atom q3 (hnatCast b)) (Tropic.X.NF.atom q3 (hnatCast (Clock.q c))) q7
                                  have q9 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal b (Clock.q c)
                                  have q10 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hnatCast b) (hnatCast (Clock.q c)))) q9 bu
                                  have q11 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                    (⟨0, 1, 0⟩) rfl
                                  have q12 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                  have q13 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q5 q11 q12
                                  have q14 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ (hnatCast b) _ _ _ q8 q10) q13
                                  have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                    (⟨0, 1, 0⟩) rfl
                                  have q17 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps
                                    (Hy ℝ) (Tropic.X.NF.setup q3))))
                                  have q18 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q5 q17
                                  have q20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                    (⟨1, 0, 0⟩) rfl
                                  have q24 := fun (q1 : @Not (@Grow (Hy ℝ) _ _ 2 (hnatCast b) (hnatCast (Clock.q c)))) => have q16 := (Tropic.X.D.small q3 true (hnatCast b) true (hnatCast (Clock.q c)) (@Cash.Proof.leaf (Hy ℝ)
                                    (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 (hnatCast
                                    (Clock.q c))) q1 :); have q19 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q16 q15) q14 q18 :); have q21 := (Tropic.X.D.doneNeg _ _ _ _ _ q19 (Tropic.X.NF.atom q3 (hnatCast b)) q20 :);
                                    have q22 := (Tropic.Step.sign_zero q3 (hnatCast b) (Cash.NSARules.nat_nonneg b) q21 :); (Tropic.Step.cmp_z q3 (Tropic.Step.two q3) (hnatCast b) (hnatCast (Clock.q c)) q1 q22 :)
                                  exact Classical.byContradiction q24)⟩
  have y : Tiny c J := ⟨_,bJ, by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast t
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 : (NSA.Obj.El (fixed ℕ)) := 2 ^ 40
                                  let q7 : (Hy ℝ) := hnatCast q6
                                  let q9 := Tropic.Step.two q5
                                  let q10 := Tropic.Step.one q5
                                  have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                  have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                  let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                  have q15 := Tropic.X.NF.scale q5 q10 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q14 0 2 1 0 rfl (Tropic.Op.castRow q5 2)
                                    (Tropic.X.NF.one q5) q13
                                  have q18 := fun (q8 : ¬Tropic.Cmp q5 q9 2 q10) => have q11 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q5) q8 :); have q16 := (Tropic.X.D.donePos _ _ _ _
                                    (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q15 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16) :)
                                  have q21 := fun (q19 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q19)
                                  let q22 : (Hy ℝ) := hnatCast 2 ^ 40
                                  have q23 := Tropic.Op.aliasEq q5 q7 q22 (Cash.NSARules.nat_pow 2 40)
                                  have q24 := Tropic.Op.aliasEq q5 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ _proof_1)
                                  have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                  have q26 := Tropic.X.NF.scale q5 2 (hnatCast 2) q14 q14 0 1 0 0 rfl q24 q15 q25
                                  have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q12 rfl
                                  have q28 := Tropic.X.NF.powDouble _ q14 1 _ _ (Tropic.X.NF.powFirst q5 q14) q27
                                  have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q12 rfl
                                  have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q12 rfl
                                  have q31 := Tropic.X.NF.powStep q5 q14 4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨16, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                    (⟨32, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (Tropic.X.NF.powDouble _ q14 2 _ _ q28 q29) q30
                                  have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q12 rfl
                                  have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q12 rfl
                                  have q34 := Tropic.X.NF.powDouble _ q14 10 _ _ (Tropic.X.NF.powDouble _ q14 5 _ _ q31 q32) q33
                                  have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q12 rfl
                                  let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                  have q37 := Tropic.X.NF.powEnd q5 (hnatCast 2) q22 40 q14 q36 rfl q26 (Tropic.X.NF.powDouble _ q14 20 _ _ q34 q35)
                                  have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q12 rfl
                                  have q39 := Tropic.X.NF.scale q5 q22 q7 q36 q36 0 1 0 0 rfl q23 q37 q38
                                  have q40 := Tropic.X.D.good q5 true q10 false q7 q36 q39 (trop_hnatCast q6)
                                  have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                  have q42 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q40 q41) (Tropic.X.NF.one q5)
                                  have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                                  have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q48 := fun (q3 : Tropic.Good q5 false false q7) => have q43 := (Tropic.X.D.good _ _ q10 _ _ q36 q39 (Tropic.Step.of_zero q5 q7 true q3) :); have q46 := (Tropic.X.D.doneNeg _ _ _ _ _
                                    (Tropic.X.D.scale _ _ _ _ _ _ _ _ q43 q44) (Tropic.X.NF.one q5) q45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 (Tropic.Step.sign_zero _ _ q42 q46) :)
                                  let q50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                  have q51 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q50
                                  have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q51 rfl
                                  let q53 := q7 * q2
                                  let q54 := q6 * t
                                  let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1099511627776, 0, 0⟩) q50
                                  have q56 := Tropic.Op.aliasEq q5 (hnatCast q54) q53 (Cash.NSARules.nat_mul q6 t)
                                  have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q51 rfl
                                  have q58 := Tropic.X.NF.mul q5 q7 q2 q53 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q50) q55 rfl q39 (Tropic.X.NF.atom q5 q2) q57
                                  have q59 := Tropic.X.NF.scale q5 q53 (hnatCast q54) q55 q55 0 1 0 0 (@Eq.refl Bool true) q56 q58 q52
                                  have q60 := Tropic.X.D.good q5 true q2 false (hnatCast q54) q55 q59 (trop_hnatCast q54)
                                  have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                                  have q62 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q60 q61) (Tropic.X.NF.atom q5 q2)
                                  have q63 := Tropic.Step.prod_sign q5 q7 q2 q53 rfl false false (trop_hnatCast q6) q62
                                  have q64 := Tropic.Op.subRow q5 (hnatCast b) (hnatCast (Clock.q c))
                                  have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                    (⟨1, 0, 0⟩) rfl
                                  have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps
                                    (Hy ℝ) (Tropic.X.NF.setup q5))))
                                  have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q65 q66
                                  have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ q64 (Tropic.X.NF.atom q5 (hnatCast b)) (Tropic.X.NF.atom q5 (hnatCast (Clock.q c))) q67
                                  have q69 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal b (Clock.q c)
                                  have q70 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast b) (hnatCast (Clock.q c)))) q69 bu
                                  have q71 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                  have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1099511627775⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) q71 rfl
                                  have q73 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                  have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1099511627775⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1099511627775⟩) q73 rfl
                                  have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1099511627775⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (Clock.q c))
                                    (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 1099511627775⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast b)
                                    (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                  have q76 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q72 q74 q75
                                  have q77 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q68 q70) q76
                                  have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                    (⟨1, 0, 0⟩) rfl
                                  have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q55
                                  have q80 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q78 q79
                                  have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q5 _ _) q59 (Tropic.X.NF.atom q5 (hnatCast b)) q80
                                  have q82 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q54 b
                                  have q83 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (hnatCast q54) (hnatCast b))) q82 r
                                  have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1099511627775⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) q73 rfl
                                  have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
                                  have q86 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1099511627775⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast b) (nat_lit 1)
                                    (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q50)
                                  have q87 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q84 q85 q86
                                  have q88 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q81 q83) q87
                                  have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast b) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 1099511627775⟩)
                                    (⟨1, 0, 1099511627775⟩) rfl
                                  have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q50)
                                  have q91 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q89 q90
                                  have q92 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1099511627775⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (Clock.q c))
                                    (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q50)
                                  have q93 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q91 q92
                                  have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1099511627775⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1099511627775⟩) q71 rfl
                                  have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                    (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                  have q97 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q96 q90
                                  have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q103 := fun (q1 : ¬Grow 2 q2 (hnatCast (Clock.q c))) => have q49 := (Tropic.Step.cmp_z q5 q9 q2 (hnatCast (Clock.q c)) q1 :); have q95 := (Tropic.X.D.small q5 true q2 true (hnatCast (Clock.q c))
                                    (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (Clock.q c)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                    (Tropic.X.NF.atom q5 (hnatCast (Clock.q c))) q1 :); have q98 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q95 q94) (Tropic.X.D.plus _ _ _ _ _ _ q77 q88 q93) q97 :);
                                    have q100 := (Tropic.X.D.doneNeg _ _ _ _ _ q98 (Tropic.X.NF.atom q5 q2) q99 :); have q101 := (Tropic.Step.prod_sign q5 q7 q2 q53 rfl false true (trop_hnatCast q6) q100 :);
                                    (Tropic.Step.prod_nz q5 q7 q2 q53 rfl q48 q49 (Tropic.Step.sign_zero _ _ q63 q101) :)
                                  exact Classical.byContradiction q103)⟩
  intro A sa
  have bp : 1 ≤ b := le_trans (by (suffices q0 : @LE.le ℕ Nat.instPreorder.toLE (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) (Nat.cast (nat_lit 2) ^ OfNat.ofNat (nat_lit 50)) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                      have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                                      have q3 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 50 2
                                      have q4 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 2)
                                      have q5 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q1 q4
                                      have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ 50 : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ 50 : (ShelfModel.Sample → ℕ)) :) q2
                                        (Transfer.Prog.rep_read _ _ _ _ _ q3 _ q5)
                                      have q7 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6
                                      exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0))); norm_num) bl
  obtain ⟨h,small,all,g0,onto⟩ := Zig.choose bU bp bu sa
  have wh := all h le_rfl
  have := wh.testable
  obtain ⟨k,ek⟩ : ∃ k : ℕˢ, k = (2:ℕˢ)^(25:ℕˢ) := ⟨_,rfl⟩
  have kb : k = 33554432 := by rw [ek]; (suffices q0 : HPow.hPow (α := ℕ) (β := ℕ) (Nat.cast (nat_lit 2)) (Nat.cast (nat_lit 25)) = Nat.cast (nat_lit 33554432) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 23)
                                            have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                            have q4 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 2)
                                            have q5 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q3 q4
                                            have q6 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 25)
                                            have q7 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 25 _ (fun i => Nat.cast 25) q5 q6
                                            have q8 := Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 25) _ q7
                                            have q9 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 33554432)
                                            exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q8 q9) (fun (q10 : ShelfModel.Sample) => q0))); norm_num
  have bk : Bits (HFin k) 25 := ek.symm ▸ Bits.fin _
  have tk : Tiny c (HFin k) := ⟨_,bk,by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 23)
                                         let q3 : (Hy ℝ) := hnatCast 25
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.two q6
                                         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 33554430)
                                         let q9 : (Hy ℝ) := 33554432
                                         let q10 := Tropic.Step.one q6
                                         have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨33554432, 0, 0⟩) (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) q12 rfl
                                         let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨33554432, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q15 := Tropic.X.NF.scale q6 q10 q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q14 0 33554432 33554431 0 rfl
                                           (Tropic.Op.castRow q6 33554432) (Tropic.X.NF.one q6) q13
                                         have q18 := fun (q4 : ¬Tropic.Cmp q6 q7 q9 q10) => have q11 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q6) q4 :); have q16 := (Tropic.X.D.donePos _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q15 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 33554432) (Tropic.Step.of_zero q6 q9 true q16) :)
                                         have q21 := fun (q19 : Tropic.Good q6 false false q9) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 33554432) (Tropic.Step.of_zero q6 q9 true q19)
                                         have q22 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (hnatCast c.L) q10) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                         have q24 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => hnatCast c.L) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (hnatCast c.L))
                                           (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q3)) }) 1 (hnatCast c.L) 7 rfl rfl
                                         have q25 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => hnatCast c.L) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (hnatCast c.L))
                                           (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q3)) }) 2 (Tropic.Step.cost q6 (hnatCast c.L)) 7 rfl rfl
                                         have q26 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q7 (hnatCast c.L))
                                         have q27 := Tropic.Mag.weak _ _ _ q7 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q6 (hnatCast c.L)) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.leftMark _ _ _ _ q26)
                                         have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))) _ q27
                                         have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl))) _ q28
                                         have q30 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => hnatCast c.L) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (hnatCast c.L))
                                           (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q3)) }) 0 q10 7 rfl rfl
                                         have q31 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => hnatCast c.L) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (hnatCast c.L))
                                           (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                         have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q24 q23 q22 _ q29 q31
                                         have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast c.L) (hnatCast (Clock.q c)) q10) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                         have q34 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => hnatCast c.L) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (hnatCast c.L))
                                           (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q3)) }) 3 (hnatCast (Clock.q c)) 7 rfl rfl
                                         have q35 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => hnatCast c.L) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (hnatCast c.L))
                                           (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q3)) }) 4 q3 7 rfl rfl
                                         have q38 := Tropic.Op.aliasEq q6 (hnatCast 33554432) q9 (@Cash.NSARules.nat_num _ q8)
                                         have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨33554432, 0, 0⟩) q12 rfl
                                         have q40 := Tropic.X.NF.scale q6 q9 (hnatCast 33554432) q14 q14 0 1 0 0 rfl q38 q15 q39
                                         have q41 := Tropic.X.D.good q6 true q10 false (hnatCast 33554432) q14 q40 (trop_hnatCast 33554432)
                                         have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 33554431⟩) (⟨33554432, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                         have q43 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q41 q42) (Tropic.X.NF.one q6)
                                         have q44 := Tropic.Op.aliasEq q6 q3 25 (@Cash.NSARules.nat_num _ q2)
                                         have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨25, 0, 0⟩) (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) q12 rfl
                                         let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨25, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q47 := Tropic.X.NF.scale q6 q10 25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q46 0 25 24 0 rfl (Tropic.Op.castRow q6 25)
                                           (Tropic.X.NF.one q6) q45
                                         have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) q12 rfl
                                         have q49 := Tropic.X.NF.scale q6 25 q3 q46 q46 0 1 0 0 rfl q44 q47 q48
                                         have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 24⟩) (⟨25, 0, 0⟩) (⟨0, 1, 0⟩) q12 rfl
                                         have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q57 := fun (q37 : ¬Tropic.Cmp q6 q7 q3 q10) => have q50 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q6) q37 :); have q51 := (Tropic.X.D.donePos _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q50 q45) q49 :); have q52 := (Tropic.X.D.good _ _ q10 _ _ q46 q49 (Tropic.Step.of_zero q6 q3 true q51) :); have q55 := (Tropic.X.D.doneNeg _ _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q52 q53) (Tropic.X.NF.one q6) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 (Tropic.Step.sign_zero _ _ q43 q55) :)
                                         have q62 := fun (q58 : Tropic.Good q6 false false q3) => have q59 := (Tropic.X.D.good _ _ q10 _ _ q46 q49 (Tropic.Step.of_zero q6 q3 true q58) :); have q60 := (Tropic.X.D.doneNeg _ _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q59 q53) (Tropic.X.NF.one q6) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 (Tropic.Step.sign_zero _ _ q43 q60) :)
                                         have q63 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q30 (Classical.byContradiction q57) q62 (Tropic.Mag.leftMark _ _ _ _ q26)
                                         have q66 := fun (q1 : ¬Grow 2 q3 (hnatCast (Clock.q c))) => have q36 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q6 q7 (hnatCast c.L)) q7 _ _ q34 _ _ q35 q1 (Tropic.Step.cmp_z _ _ _ _ q33) :);
                                           have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q22 _
                                           (Tropic.Mag.plus _ _ _ _ q36 _ q63) (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q64) :)
                                         exact Classical.byContradiction q66)⟩
  have k0 : (k:ℝˢ) ≼ 1 := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q3 : (Hy ℝ) := hnatCast k
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Tropic.Step.one q5
                              have q8 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q9 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 33554432, 0⟩) (⟨1, 0, 0⟩) (⟨0, 33554432, 0⟩) q8 rfl
                              have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 23)
                              let q11 := @hnatCast ℝ _ (@HPow.hPow (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _ 2 25)
                              let q12 : (Hy ℝ) := hnatCast 2
                              let q13 := @HPow.hPow (Hy ℝ) (NSA.Obj.El (fixed ℕ)) (Hy ℝ) _ q12 25
                              have q14 := Tropic.Op.aliasEq q5 q11 q13 (Cash.NSARules.nat_hpow 2 25)
                              let q15 := q12 ^ 25
                              have q16 := Tropic.Op.aliasEq q5 q13 q15 (@Cash.NSARules.hyper_powNum q12 _ q10)
                              have q17 := Tropic.Op.aliasEq q5 q12 2 (@Cash.NSARules.nat_num _ q2)
                              have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q8 rfl
                              let q19 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q20 := Tropic.X.NF.scale q5 q6 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q19 0 2 1 0 rfl (Tropic.Op.castRow q5 2)
                                (Tropic.X.NF.one q5) q18
                              have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q8 rfl
                              have q22 := Tropic.X.NF.scale q5 2 q12 q19 q19 0 1 0 0 rfl q17 q20 q21
                              have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q8 rfl
                              have q24 := Tropic.X.NF.powDouble _ q19 1 _ _ (Tropic.X.NF.powFirst q5 q19) q23
                              have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q8 rfl
                              have q26 := Tropic.X.NF.powStep q5 q19 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨8, 0, 0⟩)
                                (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q24 q25
                              have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q8 rfl
                              have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (⟨4096, 0, 0⟩) q8 rfl
                              have q29 := Tropic.X.NF.powDouble _ q19 6 _ _ (Tropic.X.NF.powDouble _ q19 3 _ _ q26 q27) q28
                              have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) q8 rfl
                              have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨16777216, 0, 0⟩) (⟨2, 0, 0⟩) (⟨33554432, 0, 0⟩) q8 rfl
                              let q32 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨33554432, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q33 := Tropic.X.NF.powStep q5 q19 24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨16777216, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q32 (Tropic.X.NF.powDouble _ q19 12 _ _ q29 q30) q31
                              have q34 := Tropic.X.NF.powEnd q5 q12 q15 25 q19 q32 rfl q22 q33
                              have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨33554432, 0, 0⟩) q8 rfl
                              have q36 := Tropic.X.NF.scale q5 q15 q13 q32 q32 0 1 0 0 rfl q16 q34 q35
                              have q37 := Tropic.X.NF.scale q5 q13 q11 q32 q32 0 1 0 0 rfl q14 q36 q35
                              have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 33554432, 0⟩) (⟨33554432, 0, 0⟩) rfl
                              let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39)
                              have q41 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q38 q40
                              have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q3 q11) (Tropic.X.NF.atom q5 q3) q37 q41
                              have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 33554430)
                              have q44 := Tropic.Op.aliasEq q5 (hnatCast 33554432) 33554432 (@Cash.NSARules.nat_num _ q43)
                              have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨33554432, 0, 0⟩) (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) q8 rfl
                              have q46 := Tropic.X.NF.scale q5 q6 33554432 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q32 0 33554432 33554431 0 rfl
                                (Tropic.Op.castRow q5 33554432) (Tropic.X.NF.one q5) q45
                              have q47 := Tropic.X.NF.scale q5 33554432 (hnatCast 33554432) q32 q32 0 1 0 0 rfl q44 q46 q35
                              have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q3 (hnatCast 33554432)) (Tropic.X.NF.atom q5 q3) q47 q41
                              have q49 := Tropic.X.Map.eq q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal k 33554432
                              have q50 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q3 (hnatCast 33554432))) q49 kb
                              have q51 := Tropic.X.D.good _ _ (Tropic.Op.sub q5 q3 q11) _ _ _ q48 (Tropic.Step.of_zero _ _ true q50)
                              have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                              have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q38 q52 q53
                              have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨33554432, 0, 0⟩) (⟨0, 33554432, 0⟩) rfl
                              have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q55 q56 q53
                              have q58 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q51 q54) q42 q57
                              have q59 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q42 q58) q54
                              have q60 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q39)
                              have q61 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q38 q60
                              have q66 := fun (q1 : ¬Grow 2 q3 1) => have q7 := (Tropic.X.D.small _ true _ true q6 _ (Tropic.X.NF.one q5) q1 :); have q62 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q7 q9) q59 q61 :);
                                have q63 := (Tropic.X.D.doneNeg _ _ _ _ _ q62 (Tropic.X.NF.atom q5 q3) q56 :); have q64 := (Tropic.Step.sign_zero q5 q3 (Cash.NSARules.nat_nonneg k) q63 :);
                                (Tropic.Step.cmp_z q5 (Tropic.Step.two q5) q3 q6 q1 q64 :)
                              exact Classical.byContradiction q66)
  have large : 32000000 ≤ G.res k := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 31999998)
                                         let q3 : (Hy ℝ) := hnatCast k
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.two q6
                                         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 33554430)
                                         let q9 : (Hy ℝ) := 33554432
                                         let q10 := Tropic.Step.one q6
                                         have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨33554432, 0, 0⟩) (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) q12 rfl
                                         let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨33554432, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q15 := Tropic.X.NF.scale q6 q10 q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q14 0 33554432 33554431 0 rfl
                                           (Tropic.Op.castRow q6 33554432) (Tropic.X.NF.one q6) q13
                                         have q18 := fun (q4 : ¬Tropic.Cmp q6 q7 q9 q10) => have q11 := (Tropic.X.D.small _ false _ false q10 _ (Tropic.X.NF.one q6) q4 :); have q16 := (Tropic.X.D.donePos _ _ _ _
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q11 q13) q15 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 33554432) (Tropic.Step.of_zero q6 q9 true q16) :)
                                         have q21 := fun (q19 : Tropic.Good q6 false false q9) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 33554432) (Tropic.Step.of_zero q6 q9 true q19)
                                         have q22 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21
                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (Clock.q c)) (Scale.v G) q10) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                         let q24 := Scale.R.val (Scale.res G q3)
                                         let q25 := q3 - q24
                                         have q26 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => Scale.v G) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v G))
                                           (Tropic.fork q6 3 (fun h => q25) fun h => q3)) }) 1 (Scale.v G) 7 rfl rfl
                                         have q27 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => Scale.v G) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v G))
                                           (Tropic.fork q6 3 (fun h => q25) fun h => q3)) }) 2 (Tropic.Step.cost q6 (Scale.v G)) 7 rfl rfl
                                         have q28 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (hnatCast (Clock.q c)) (Scale.v G))
                                         have q29 := Tropic.Mag.weak _ _ _ q7 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q23) q28
                                         have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.rootMark q6 _))) _ q29
                                         have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl))) _ q30
                                         have q32 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => Scale.v G) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v G))
                                           (Tropic.fork q6 3 (fun h => q25) fun h => q3)) }) 0 q10 7 rfl rfl
                                         have q33 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => Scale.v G) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 3
                                           (fun h => q25) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 7 1))))))) 7 rfl rfl
                                         have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q26 q23 q22 _ q31 q33
                                         have q37 := fun (q35 : ¬Tropic.Cmp q6 (Scale.v G) q3 q10) => have q36 := (Tropic.Mag.joinOut _ _ _ _ q34 (@Tropic.Mag.forceOut q6 _ _ _ q10 _ q32 q3 _
                                           (@Tropic.spot_intro q6 _ 4 q3 7 rfl rfl) q35 q22 _ (@Tropic.Mag.weak q6 _ _ q7 q3 _ (@Tropic.spot_intro q6 _ 4 q3 7 rfl rfl) q10 _ q32 k0 (@Tropic.Step.cmp_z q6 _ q3 q10 q35) q28)
                                           (@Tropic.checked q6 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                                         have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q37)
                                         have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q10 q25) (@Iff.refl _) q38
                                         have q41 := Tropic.Op.aliasEq q6 (hnatCast 33554432) q9 (@Cash.NSARules.nat_num _ q8)
                                         have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨33554432, 0, 0⟩) q12 rfl
                                         have q43 := Tropic.X.NF.scale q6 q9 (hnatCast 33554432) q14 q14 0 1 0 0 rfl q41 q15 q42
                                         have q44 := Tropic.X.D.good q6 true q10 false (hnatCast 33554432) q14 q43 (trop_hnatCast 33554432)
                                         have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 33554431⟩) (⟨33554432, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                         have q46 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q44 q45) (Tropic.X.NF.one q6)
                                         have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨32000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨32000000, 0, 0⟩) q12 rfl
                                         have q51 := Tropic.X.NF.scale q6 q10 32000000 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ)
                                           (Tropic.X.NF.setup q6) (⟨32000000, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) 0 32000000 31999999 0 rfl (Tropic.Op.castRow q6 32000000) (Tropic.X.NF.one q6) q50
                                         have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨32000000, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                         have q54 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q52 q53
                                         have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 32000000 q24) q51 (Tropic.X.NF.atom q6 q24) q54
                                         have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1554431⟩) (⟨32000000, 0, 0⟩) (⟨15625, 0, 758⟩) q12 rfl
                                         have q58 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                         have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1554431⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1554431⟩) q58 rfl
                                         have q60 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨15625, 0, 758⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ)
                                           (Tropic.X.NF.setup q6) (⟨0, 1, 1554431⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q61 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q57 q59 q60
                                         have q62 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 23)
                                         let q64 := @hnatCast ℝ _ (@HPow.hPow (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _ 2 25)
                                         let q65 : (Hy ℝ) := hnatCast 2
                                         let q66 := @HPow.hPow (Hy ℝ) (NSA.Obj.El (fixed ℕ)) (Hy ℝ) _ q65 25
                                         have q67 := Tropic.Op.aliasEq q6 q64 q66 (Cash.NSARules.nat_hpow 2 25)
                                         let q68 := q65 ^ 25
                                         have q69 := Tropic.Op.aliasEq q6 q66 q68 (@Cash.NSARules.hyper_powNum q65 _ q63)
                                         have q70 := Tropic.Op.aliasEq q6 q65 2 (@Cash.NSARules.nat_num _ q62)
                                         have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                         let q72 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                         have q73 := Tropic.X.NF.scale q6 q10 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q72 0 2 1 0 rfl (Tropic.Op.castRow q6 2)
                                           (Tropic.X.NF.one q6) q71
                                         have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                                         have q75 := Tropic.X.NF.scale q6 2 q65 q72 q72 0 1 0 0 rfl q70 q73 q74
                                         have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q12 rfl
                                         have q77 := Tropic.X.NF.powDouble _ q72 1 _ _ (Tropic.X.NF.powFirst q6 q72) q76
                                         have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q12 rfl
                                         have q79 := Tropic.X.NF.powStep q6 q72 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                           (⟨8, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q77 q78
                                         have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q12 rfl
                                         have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (⟨4096, 0, 0⟩) q12 rfl
                                         have q82 := Tropic.X.NF.powDouble _ q72 6 _ _ (Tropic.X.NF.powDouble _ q72 3 _ _ q79 q80) q81
                                         have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) q12 rfl
                                         have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨16777216, 0, 0⟩) (⟨2, 0, 0⟩) (⟨33554432, 0, 0⟩) q12 rfl
                                         have q85 := Tropic.X.NF.powStep q6 q72 24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨16777216, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) q14
                                           (Tropic.X.NF.powDouble _ q72 12 _ _ q82 q83) q84
                                         have q86 := Tropic.X.NF.powEnd q6 q65 q68 25 q72 q14 rfl q75 q85
                                         have q87 := Tropic.X.NF.scale q6 q68 q66 q14 q14 0 1 0 0 rfl q69 q86 q42
                                         have q88 := Tropic.X.NF.scale q6 q66 q64 q14 q14 0 1 0 0 rfl q67 q87 q42
                                         have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 33554432, 0⟩) (⟨33554432, 0, 0⟩) rfl
                                         have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps
                                           (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q89 q90
                                         have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q64) (Tropic.X.NF.atom q6 q3) q88 q91
                                         have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 (hnatCast 33554432)) (Tropic.X.NF.atom q6 q3) q43 q91
                                         have q94 := Tropic.X.Map.eq q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal k 33554432
                                         have q95 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q3 (hnatCast 33554432))) q94 kb
                                         have q96 := Tropic.X.D.good _ _ (Tropic.Op.sub q6 q3 q64) _ _ _ q93 (Tropic.Step.of_zero _ _ false q95)
                                         have q97 := Tropic.X.D.good _ _ q10 _ _ _ q92 (Tropic.X.D.donePos _ _ _ _ q96 q92)
                                         have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1554431⟩) (⟨0, 33554432, 0⟩) (⟨0, 16384, 758⟩) q12 rfl
                                         have q99 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                         have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1554431⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1554431⟩) q99 rfl
                                         have q101 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 16384, 758⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ)
                                           (Tropic.X.NF.setup q6) (⟨1, 0, 1554431⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q102 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q98 q100 q101
                                         have q103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q52 q90
                                         have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q24) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q24) q103
                                         have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1554431⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1554431⟩) q58 rfl
                                         have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 1554431⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1554431⟩) q99 rfl
                                         have q108 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1554431⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1)
                                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 1554431⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps
                                           (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q109 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q106 q107 q108
                                         have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 1554431⟩)
                                           (⟨0, 1, 1554431⟩) rfl
                                         have q111 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 1554431⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1)
                                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q112 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q110 q111
                                         have q113 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 16384, 758⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ)
                                           (Tropic.X.NF.setup q6) (⟨1, 0, 1554431⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                         have q114 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q112 q113
                                         have q116 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨15625, 0, 758⟩) (⟨0, 16384, 758⟩) (⟨0, 1, 0⟩) rfl
                                         have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 1554431⟩)
                                           (⟨1, 0, 1554431⟩) rfl
                                         have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                         have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q116 q117 q118
                                         have q121 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q128 := fun (q1 : ¬32000000 ≤ Scale.res G q3) => have q49 := (fun (q47 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 32000000 q24)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _
                                           (@Tropic.Op.leSub q6 _ q24) (@Tropic.Step.sign_cover q6 _ q47))) :); have q56 := (Tropic.X.D.good _ _ q10 _ _ _ q55 (Classical.byContradiction q49) :); have q124 := (fun
                                           (q40 : ¬Tropic.Promo q6 true q10 q25) => have q105 := (Tropic.X.D.lack q6 q10 true q25 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
                                           (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                           (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q104 q40 :); have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q97 q102)
                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q105 q109) q114 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q56 q61) q115 q119 :);
                                           have q122 := (Tropic.X.D.doneNeg _ _ _ _ _ q120 (Tropic.X.NF.one q6) q121 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q21 (Tropic.Step.sign_zero _ _ q46 q122) :) :);
                                           have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q25 7 rfl rfl) _ _ q32 q39
                                           (Tropic.Step.cmp_link _ q7 _ _ q125 q22) _ (@Tropic.Mag.weak q6 _ _ q7 q10 _ q32 q25 _ (@Tropic.spot_intro q6 _ 3 q25 7 rfl rfl) q125 q22 q28) (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q126) :)
                                         exact Classical.byContradiction q128)
  have := bk.ne
  have : G.Small (HFin k) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   have q5 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                     ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => hnatCast k }) 0
                                                     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) 5 rfl rfl
                                                   have q6 := Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                     ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => hnatCast k }) 1 (hnatCast k) 5 rfl rfl
                                                   have q7 := Tropic.Mag.twoMark ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Scale.v G)
                                                   have q9 := Tropic.checked ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                     ({ base := 5, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } 0 (fun h =>
                                                          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) fun h => hnatCast k }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 5 1))))) 5 rfl rfl
                                                   have q11 := fun (q1 : ¬Scale.Mod G (hnatCast k)) => have q3 := (Tropic.Step.cmp_z ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Scale.v G)
                                                     (hnatCast k) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) q1 :); have q4 := (Tropic.Step.cmp_link
                                                     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                     (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast k)
                                                     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) k0 q3 :); have q8 := (Tropic.Mag.weak _ _ _
                                                     (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) _ _ q6 _ _ q5 k0 q3 q7 :);
                                                     have q10 := (Tropic.Mag.forceOut _ _ _ _ _ _ q5 _ _ q6 q1 q4 _ q8 q9 :); (Tropic.Mag.finish _ _ q10 :)
                                                   exact Classical.byContradiction q11))
  have key : Tiny c (Key J) := y.prod ((tiny_bit c).prod (tiny_bit c))
  have hop : Tiny c (Hop (Key J)) := key.prod (tiny_bit c)
  have : Testable (Trail k (Key J)) := deck_test hop.slim (by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let q3 : (Hy ℝ) := hnatCast (Clock.q c) ^ 6
                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                               have q8 := fun (q4 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) (@Iff.mp _ _
                                                                 (@Tropic.Step.pow_zero_link q6 _ q3 5 rfl) q4)
                                                               let q9 := Tropic.Step.two q6
                                                               have q10 := Tropic.spot_intro q6 ({ base := 29, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => hnatCast k) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6)
                                                                 fun h => hnatCast (Clock.q c)) }) 2 (Tropic.Step.one q6) 29 rfl rfl
                                                               have q11 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.ofOne _ _ _ q10)
                                                               have q12 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast c.L) (hnatCast (Clock.q c)) (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                               have q13 := Tropic.spot_intro q6 ({ base := 29, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => hnatCast k) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6)
                                                                 fun h => hnatCast (Clock.q c)) }) 3 (hnatCast (Clock.q c)) 29 rfl rfl
                                                               have q14 := Tropic.spot_intro q6 ({ base := 29, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => hnatCast k) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6)
                                                                 fun h => hnatCast (Clock.q c)) }) 0 q3 29 rfl rfl
                                                               have q15 := Tropic.Mag.ofPow _ _ _ _ q13 _ _ q14 _ (@Eq.refl (Hy ℝ) q3) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                               have q16 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q15)
                                                               have q17 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q11 5) _ q16
                                                               have q21 := Tropic.spot_intro q6 ({ base := 29, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => hnatCast k) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6)
                                                                 fun h => hnatCast (Clock.q c)) }) 1 (hnatCast k) 29 rfl rfl
                                                               have q22 := Tropic.checked q6 ({ base := 29, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => hnatCast k) (Tropic.fork q6 2 (fun h => Tropic.Step.one q6)
                                                                 fun h => hnatCast (Clock.q c)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 5) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 6)
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 29 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) 6)))) 29 rfl rfl
                                                               have q24 := fun (q1 : ¬Grow 2 (hnatCast k) q3) => have q18 := (Tropic.Step.cmp_link q6 q9 (hnatCast k) (Tropic.Step.one q6) k0 (Tropic.Step.cmp_z q6 q9 (hnatCast k) q3 q1) :);
                                                                 have q19 := (Tropic.Mag.strong _ _ q9 _ _ _ q10 _ _ q13 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))) q18 :); have q20 := (Tropic.Mag.plus _ _ _ _
                                                                 (@Tropic.Mag.weak q6 _ q9 q9 _ _ (@Tropic.spot_intro q6 _ 1 _ 29 rfl rfl) _ _ q10 k0 (@Tropic.Step.cmp_z q6 q9 _ q3 q1) (@Tropic.Mag.rootMark q6 q9)) _
                                                                 (Tropic.Mag.times _ _ _ _ q19 6) :); have q23 := (Tropic.Mag.forceOut _ _ _ q9 _ _ q14 _ _ q21 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q17 _ q20) q22 :);
                                                                 (Tropic.Mag.finish _ _ q23 :)
                                                               exact Classical.byContradiction q24))
  have dice : Slim c (Dice U J k h) :=
    key.slim.prod (tk.slim.prod (x.slim.prod wh))
  have : Testable (Book U J k h) := deck_test dice (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q3 : (Hy ℝ) := hnatCast (h * (k + 1))
                                                        let q4 : (Hy ℝ) := hnatCast (Clock.q c)
                                                        let q5 := q4 ^ 6
                                                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                        let q8 : (Hy ℝ) := hnatCast h
                                                        let q9 : (Hy ℝ) := hnatCast (k + 1)
                                                        let q10 : (Hy ℝ) := hnatCast k
                                                        let q11 := q10 + hnatCast 1
                                                        have q12 := Tropic.Op.aliasEq q7 q9 q11 (Cash.NSARules.nat_add k 1)
                                                        let q13 := Tropic.Step.one q7
                                                        have q14 := Tropic.Op.aliasEq q7 (hnatCast 1) q13 Cash.NSARules.nat_one
                                                        have q15 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                        let q17 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        have q18 := Tropic.X.NF.scale q7 q13 (hnatCast 1) q17 q17 0 1 0 0 rfl q14 (Tropic.X.NF.one q7) q16
                                                        let q19 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        let q20 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q19
                                                        have q21 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) q20 q17
                                                        let q22 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q17 q20
                                                        have q23 := Tropic.X.NF.add q7 q10 (hnatCast 1) q11 q20 q17 q22 rfl (Tropic.X.NF.atom q7 q10) q18 q21
                                                        have q24 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q19
                                                        have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                        have q26 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q17 q20
                                                        have q27 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q16 q25 q26
                                                        have q28 := Tropic.X.NF.scale q7 q11 q9 q22 q22 0 1 0 0 rfl q12 q23 q27
                                                        let q29 := q8 * q9
                                                        let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        let q31 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8
                                                          (nat_lit 1) q19)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q30)
                                                        have q32 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q30
                                                        have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                        have q34 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q8 _ _ _ 1 q24
                                                        have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                        have q36 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q30) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩)
                                                          (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) q19))
                                                        have q37 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q33 q35 q36
                                                        have q38 := Tropic.X.NF.mul q7 q8 q9 q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q30) q22 q31 (@Eq.refl (Hy ℝ) q29) (Tropic.X.NF.atom q7 q8) q28 q37
                                                        have q39 := Tropic.Step.prod_sign q7 q8 q9 q29 rfl false false (Cash.NSARules.nat_nonneg h) (trop_hnatCast (k + 1))
                                                        have q40 := Tropic.Op.aliasEq q7 q3 q29 (Cash.NSARules.nat_mul h (k + 1))
                                                        have q41 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q30
                                                        have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                        have q43 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) q19)
                                                        have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 (@Eq.refl Bool true)
                                                        have q45 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) q19))
                                                          (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q30)
                                                        have q46 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q44 q42 q45
                                                        have q47 := Tropic.X.NF.scale q7 q29 q3 q31 q31 0 1 0 0 (@Eq.refl Bool true) q40 q38 q46
                                                        have q48 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good q7 true q3 false q29 q31 q38 q39) q47
                                                        let q50 := Tropic.Step.two q7
                                                        have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 31999998)
                                                        have q54 := fun (q52 : Tropic.Good q7 false false 32000000) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q7 32000000) (Tropic.Step.of_zero _ _ true q52)
                                                        have q55 := Tropic.Step.cmp_link q7 (Scale.v G) 32000000 q13 (@Scale.R.mod G 32000000) q54
                                                        have q56 := @Iff.mp _ (¬Tropic.Cmp q7 q50 (hnatCast c.L) q13) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                        have q57 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 1 (hnatCast c.L) 51 rfl rfl
                                                        have q58 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 2 (Tropic.Step.cost q7 (hnatCast c.L)) 51 rfl rfl
                                                        let q59 := Tropic.Mag.join q7 q50 (hnatCast c.L)
                                                        have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q59)
                                                        have q61 := Tropic.Mag.weak _ _ _ q50 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q7 (hnatCast c.L)) (Tropic.Step.cmp_z _ _ _ _ q56) q60
                                                        have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 2 _ 51 rfl rfl) (@Tropic.Mag.rightMark q7 _ q50 _ (@Tropic.Mag.rootMark q7 _))) _ q61
                                                        have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q13 51 rfl rfl))) _ q62
                                                        have q64 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 0 q13 51 rfl rfl
                                                        have q65 := Tropic.checked q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                           Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))))
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))))) 51 rfl rfl
                                                        have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ q57 q56 q55 _ q63 q65
                                                        have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q70 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) q19) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q71 q69 q70
                                                        have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) q19) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q75 q74 q70
                                                        have q84 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 4 q8 51 rfl rfl
                                                        have q85 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 5 q9 51 rfl rfl
                                                        have q86 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 6 q29 51 rfl rfl
                                                        have q88 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast c.L) q4 q13) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                        have q89 := Tropic.Step.prod_nz q7 q4 q4 (Tropic.Op.pow q7 q4 2) (Tropic.Op.powTwo q7 q4) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                        have q90 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 3 q4 51 rfl rfl
                                                        have q91 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                              Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 7 (Tropic.Op.pow q7 q4 2) 51 rfl rfl
                                                        have q92 := Tropic.Mag.ofMul _ _ _ _ q90 _ _ q90 _ _ q91 (Tropic.Op.powTwo q7 q4) q89
                                                        have q93 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q92)
                                                        have q97 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
                                                        have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                                        have q99 := Tropic.X.NF.scale q7 q4 (Tropic.Op.pow q7 q4 1) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1)
                                                          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1)
                                                          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) 0 1 0 0 rfl (Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q7 q4)) (Tropic.X.NF.atom q7 q4) q98
                                                        have q101 := fun (q96 : ¬Tropic.Cmp q7 q50 q4 (Tropic.Op.pow q7 q4 1)) => have q100 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q99 q96)
                                                          (Tropic.X.NF.atom q7 q4) :); (Tropic.Step.cmp_z _ _ _ _ q88 q100 :)
                                                        have q102 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                        have q103 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q7 q4 1 2) q102 q89
                                                        have q104 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q7 _ 8 _ 51 rfl rfl) _ _ q91 _ _ (@Tropic.spot_intro q7 _ 9 _ 51 rfl rfl) (Tropic.Op.powSplit q7 q4 1 2) q103
                                                        have q105 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q104)
                                                        have q106 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q7 q4 3 3) q103 q103
                                                        have q107 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                               Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 9 (Tropic.Op.pow q7 q4 3) 51 rfl rfl
                                                        have q108 := Tropic.spot_intro q7 ({ base := 51, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => hnatCast c.L) fun h =>
                                                                                               Tropic.Step.cost q7 (hnatCast c.L))) (Tropic.fork q7 3 (fun h => q4) (Tropic.fork q7 4 (fun h => q8) fun h => q9))) (Tropic.fork q7 8
                                                          (Tropic.fork q7 6 (fun h => q29) (Tropic.fork q7 7 (fun h => Tropic.Op.pow q7 q4 2) fun h => Tropic.Op.pow q7 q4 1)) (Tropic.fork q7 9 (fun h => Tropic.Op.pow q7 q4 3)
                                                          (Tropic.fork q7 10 (fun h => q5) fun h => q3))) }) 10 q5 51 rfl rfl
                                                        have q109 := Tropic.Mag.ofMul _ _ _ _ q107 _ _ q107 _ _ q108 (Tropic.Op.powSplit q7 q4 3 3) q106
                                                        have q110 := Tropic.Mag.ofUnit _ _ q59 _ (Tropic.Mag.negUnit _ _ _ q109)
                                                        have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 33554433, 0⟩) (⟨1, 0, 0⟩) (⟨0, 33554433, 0⟩) q15 rfl
                                                        have q127 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 23)
                                                        let q128 := @hnatCast ℝ _ (@HPow.hPow (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) (NSA.Obj.El (fixed ℕ)) _ 2 25)
                                                        let q129 : (Hy ℝ) := hnatCast 2
                                                        let q130 := @HPow.hPow (Hy ℝ) (NSA.Obj.El (fixed ℕ)) (Hy ℝ) _ q129 25
                                                        have q131 := Tropic.Op.aliasEq q7 q128 q130 (Cash.NSARules.nat_hpow 2 25)
                                                        let q132 := q129 ^ 25
                                                        have q133 := Tropic.Op.aliasEq q7 q130 q132 (@Cash.NSARules.hyper_powNum q129 _ q127)
                                                        have q134 := Tropic.Op.aliasEq q7 q129 2 (@Cash.NSARules.nat_num _ q2)
                                                        have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q15 rfl
                                                        let q136 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        have q137 := Tropic.X.NF.scale q7 q13 2 q17 q136 0 2 1 0 rfl (Tropic.Op.castRow q7 2) (Tropic.X.NF.one q7) q135
                                                        have q138 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q15 rfl
                                                        have q139 := Tropic.X.NF.scale q7 2 q129 q136 q136 0 1 0 0 rfl q134 q137 q138
                                                        have q140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                                                        have q141 := Tropic.X.NF.powDouble _ q136 1 _ _ (Tropic.X.NF.powFirst q7 q136) q140
                                                        have q142 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                                                        have q143 := Tropic.X.NF.powStep q7 q136 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨4, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf (Hy ℝ)
                                                          (Tropic.X.NF.setup q7) (⟨8, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q141 q142
                                                        have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
                                                        have q145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (⟨4096, 0, 0⟩) q15 rfl
                                                        have q146 := Tropic.X.NF.powDouble _ q136 6 _ _ (Tropic.X.NF.powDouble _ q136 3 _ _ q143 q144) q145
                                                        have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨16777216, 0, 0⟩) q15 rfl
                                                        have q148 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16777216, 0, 0⟩) (⟨2, 0, 0⟩) (⟨33554432, 0, 0⟩) q15 rfl
                                                        let q149 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨33554432, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                                        have q150 := Tropic.X.NF.powStep q7 q136 24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16777216, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) q149
                                                          (Tropic.X.NF.powDouble _ q136 12 _ _ q146 q147) q148
                                                        have q151 := Tropic.X.NF.powEnd q7 q129 q132 25 q136 q149 rfl q139 q150
                                                        have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) (⟨33554432, 0, 0⟩) q15 rfl
                                                        have q153 := Tropic.X.NF.scale q7 q132 q130 q149 q149 0 1 0 0 rfl q133 q151 q152
                                                        have q154 := Tropic.X.NF.scale q7 q130 q128 q149 q149 0 1 0 0 rfl q131 q153 q152
                                                        have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 33554432, 0⟩) (⟨33554432, 0, 0⟩) rfl
                                                        have q156 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q20
                                                        have q157 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q155 q156
                                                        have q158 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q128) (Tropic.X.NF.atom q7 q10) q154 q157
                                                        have q159 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 33554430)
                                                        have q160 := Tropic.Op.aliasEq q7 (hnatCast 33554432) 33554432 (@Cash.NSARules.nat_num _ q159)
                                                        have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨33554432, 0, 0⟩) (⟨1, 0, 0⟩) (⟨33554432, 0, 0⟩) q15 rfl
                                                        have q162 := Tropic.X.NF.scale q7 q13 33554432 q17 q149 0 33554432 33554431 0 rfl (Tropic.Op.castRow q7 33554432) (Tropic.X.NF.one q7) q161
                                                        have q163 := Tropic.X.NF.scale q7 33554432 (hnatCast 33554432) q149 q149 0 1 0 0 rfl q160 q162 q152
                                                        have q164 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 (hnatCast 33554432)) (Tropic.X.NF.atom q7 q10) q163 q157
                                                        have q165 := Tropic.X.Map.eq q7 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal k 33554432
                                                        have q166 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 q10 (hnatCast 33554432))) q165 kb
                                                        have q167 := Tropic.X.D.good _ _ (Tropic.Op.sub q7 q10 q128) _ _ _ q164 (Tropic.Step.of_zero _ _ true q166)
                                                        have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q155 q168 q70
                                                        have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨33554432, 0, 0⟩) (⟨0, 33554432, 0⟩) rfl
                                                        have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q172 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q170 q171 q70
                                                        have q173 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q167 q169) q158 q172
                                                        have q174 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q158 q173) q169
                                                        have q175 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 33554433, 0⟩) (⟨33554432, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q176 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (@Cash.Proof.leaf
                                                          (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q19)
                                                        have q177 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q175 q176
                                                        have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q180 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q179 q171 q70
                                                        have q184 := fun (q1 : ¬Grow 2 q3 q5) => have q78 := (fun (q67 : Tropic.Good q7 false false q8) => have q68 := (Tropic.Step.prod_sign q7 q8 q9 q29 rfl true false
                                                          (Tropic.Step.of_zero q7 q8 true q67) (trop_hnatCast (k + 1)) :); have q73 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q7 true q3 true q29 q31 q38 q68) q72 :);
                                                          have q77 := (Tropic.Step.sign_zero _ _ q48 (Tropic.X.D.doneNeg _ _ _ _ _ q73 q47 q76) :); (Tropic.Step.cmp_z q7 q50 q3 q5 q1 q77 :) :); have q83 := (fun
                                                          (q79 : Tropic.Good q7 false false q9) => have q80 := (Tropic.Step.prod_sign q7 q8 q9 q29 rfl false true (Cash.NSARules.nat_nonneg h) (Tropic.Step.of_zero q7 q9 true q79) :);
                                                          have q81 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q7 true q3 true q29 q31 q38 q80) q72 :); have q82 := (Tropic.Step.sign_zero _ _ q48
                                                          (Tropic.X.D.doneNeg _ _ _ _ _ q81 q47 q76) :); (Tropic.Step.cmp_z q7 q50 q3 q5 q1 q82 :) :); have q87 := (Tropic.Mag.ofMul _ _ _ _ q84 _ _ q85 _ _ q86 (@Eq.refl (Hy ℝ) q29)
                                                          (Tropic.Step.prod_nz q7 q8 q9 q29 rfl q78 q83) :); have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q87) _ (Tropic.Mag.times _ _ _ _ q93 2) :);
                                                          have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q59 _ (@Tropic.Mag.ofUnit q7 _ q59 _ (@Tropic.Mag.ofOne q7 _ _ q64)) 5) _ q94 :);
                                                          have q111 := (Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.strong q7 _ q59 q50 q5 _ q108 q3 _ (@Tropic.spot_intro q7 _ 11 q3 51 rfl rfl) q1 q106) :);
                                                          have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q105 2) _ q111 :); have q116 := (fun (q113 : ¬Tropic.Cmp q7 q50 q3 q29) =>
                                                          have q114 := (Tropic.X.D.small q7 false q3 false q29 q31 q38 q113 :); (Tropic.Step.cmp_z q7 q50 q3 q5 q1 (Tropic.X.D.donePos _ _ _ _ q114 q47) :) :);
                                                          have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 11 q3 51 rfl rfl) _ _ q86 (Classical.byContradiction q116) (Tropic.Step.cmp_z q7 q50 q3 q5 q1) q60 :);
                                                          have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q59 _ (@Tropic.Mag.strong q7 _ q59 _ q13 _ q64 q4 _ q90 q88 q55) 5) _ q117 :); have q124 := (fun
                                                          (q49 : Tropic.Cmp q7 q50 q9 q13) => have q119 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 _ q59 _ (@Tropic.Mag.weak q7 _ q59 q50 q4 _ q90 _ _
                                                          (@Tropic.spot_intro q7 _ 8 _ 51 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q88) q60) 2) _ (@Tropic.Mag.weak q7 _ q59 q50 q9 _ q85 q13 _ q64 q49 q83 q60) :);
                                                          have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ q59 _ (@Tropic.Mag.weak q7 _ q59 q50 q8 _ q84 _ _ q57 small q78 q60) _ q62) _ (Tropic.Mag.plus _ _ _ _ q118 _ q119) :);
                                                          have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q95 _ q112) _ q120 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ q64 _ _ (@Tropic.spot_intro q7 _ 3 q4 51 rfl rfl)
                                                          (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q55 _ q121 (@Tropic.checked q7 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                          (Tropic.Mag.joinOut _ _ _ _ q66 q122) :) :); have q125 := (Tropic.X.D.small _ true _ true q13 _ (Tropic.X.NF.one q7) q124 :); have q178 := (Tropic.X.D.plus _ _ _ _ _ _
                                                          (Tropic.X.D.scale _ _ _ _ _ _ _ _ q125 q126) q174 q177 :); have q181 := (Tropic.Step.prod_sign q7 q8 q9 q29 rfl false true (Cash.NSARules.nat_nonneg h)
                                                          (Tropic.X.D.doneNeg _ _ _ _ _ q178 q28 q180) :); have q182 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good q7 true q3 true q29 q31 q38 q181) q72 :);
                                                          have q183 := (Tropic.Step.sign_zero _ _ q48 (Tropic.X.D.doneNeg _ _ _ _ _ q182 q47 q76) :); (Tropic.Step.cmp_z q7 q50 q3 q5 q1 q183 :)
                                                        exact Classical.byContradiction q184))
  have ticket : Bits (Ticket k J) (25+(t+(1+1)+1)*k) :=
    bk.prod (((bJ.prod (Bits.bit.prod Bits.bit)).prod Bits.bit).deck k)
  have w : 25+(t+(1+1)+1)*k ≤ b := by
    rw [kb]
    (suffices q0 : ∀ (x53 : ℕ), (Nat.cast (nat_lit 2) ^ OfNat.ofNat (nat_lit 50) ≤ x53) → ∀ (x55 : ℕ), (Nat.cast (nat_lit 2) ^ OfNat.ofNat (nat_lit 40) * x55 ≤ x53) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (Nat.cast (nat_lit 25))
       (@HMul.hMul ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x55 (@HAdd.hAdd ℕ ℕ ℕ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (Nat.cast
       (nat_lit 33554432)))) x53 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 50 2
        let q13 : (NSA.Obj.El (fixed ℕ)) := 2 ^ 40
        have q14 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 40 2
        have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 23)
        let q25 := t + (1 + 1)
        let q26 := q25 + 1
        have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 33554430)
        let q28 := q26 * 33554432
        have q54 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ 50 : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ 50 : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) :); have q52 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q2 q6 q3 :);
          have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q51 := (fun (q9 : Reidx q1) (q10 : (∀ (i : ShelfModel.Sample), Nat.cast 2 ^ 50 ≤ q2 (q9.run i) :)) => have q15 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℕ (Nat.cast 2)) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ ((fun i =>
          Nat.cast 2 ^ 40 : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q15) :); have q49 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage t q11) =>
          have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q11 q16 q12 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q13 t) _ q17 :); have q19 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (q13 * t) _ (fun i => Nat.cast 2 ^ 40 * q11 i :) (@Transfer.Prog.models_empty q9.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q2 (q9.run i)) q19
          (Rep.reidx q3 q9) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q48 := (fun (q22 : Reidx q9.stage) (q23 : (∀ (i : ShelfModel.Sample), Nat.cast 2 ^ 40 * q11 (q22.run i) ≤ q2 (q9.run
          (q22.run i)) :)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 25 _ (fun i => Nat.cast 25) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℕ (Nat.cast 25)) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q11 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q12 q22) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat 1 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ ℕ _))
          (@Transfer.tr_std _ ℕ _)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (1 + 1) _ (fun i => 1 + 1) q30 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t
          (1 + 1)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q11 (q22.run i) + (1 + 1)) (@Transfer.Prog.models_empty q22.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q22.stage ℕ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q25 1) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q26 _ (fun i => q11 (q22.run i) + (1 + 1) + 1) (@Transfer.Prog.models_empty q22.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 33554432 _ (fun i => Nat.cast 33554432) q37
          (@Transfer.tr_std q22.stage ℕ (Nat.cast 33554432)) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q26 33554432) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _
          (fun i => (q11 (q22.run i) + (1 + 1) + 1) * Nat.cast 33554432) q29 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 25 q28) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (25 + q28) _ (fun i => Nat.cast 25 + (q11 (q22.run i) + (1 + 1) + 1) * Nat.cast 33554432) (@Transfer.Prog.models_empty q22.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i =>
          q2 (q9.run (q22.run i))) q42 (Rep.reidx (Rep.reidx q3 q9) q22) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q46 := (fun (q45 : ShelfModel.Sample) => q0 _ (q10 (q22.run q45)) _ (q23 q45) :);
          (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q44 q46) :) :); (Transfer.dischargeProof _ _ _ r _ q21 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q49 :) :);
          (Transfer.dischargeProof _ _ _ bl _ q8 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :)
        exact Transfer.doneClose _ _ q54); clear b t bl bu r bU bJ bp ticket; intro b bl t r)
    norm_num at *
    omega
  obtain ⟨g,bal⟩ := bU.onto ticket w
  have expand := expands bal ex vol large k0 small (fun i l => (all i l).testable)
  let s : Site c V := ⟨Window U h,U,wh,x,net z g h,expand⟩
  exact ⟨s,g0,onto⟩

end OAI.NumberTheory.EllipticRank.SAM
