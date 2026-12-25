-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Field

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Gain

variable {I : NSA.Obj.{0}}

open Classical in
def blink (s : HFinset I) : IV I := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → ℤ) (fun ρ i => if i ∈ (delta% ρ.2) then 1 else 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) s) (IV I) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q12 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2
                                           (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                           (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q7 (@Transfer.tr_std q4.stage Type ℤ) :);
                                           have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q5 q7 q6 :);
                                           have q11 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → ℤ) (fun ρ i => if i ∈ ρ.2 then 1 else 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                           (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) s) (IV I) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q10 q9 :);
                                           (Transfer.doneBase q4.stage _ q11 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                           (@Transfer.Prog.models_empty q1) q3)) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
                                         exact Transfer.doneClose _ _ q16))

theorem blink_binary (e : Seats I) (s) : Binary (stamp e (blink s)) := by
  intro b
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · rw [stamp_hit]; (suffices q0 : ∀ {x7 : Type}, ∀ (x8 : Finset x7), ∀ (capture : ℕ), ∀ (x10 : Fin capture), ∀ (x11 : x7), @Or (@Eq ℤ ((fun (i : x7) => @ite Int (@Membership.mem x7 (Finset x7) (@SetLike.instMembership (Finset x7) x7
                       (@Finset.instSetLike x7)) x8 i) (@Finset.decidableMem x7 (fun (a b : x7) => Classical.propDecidable (@Eq x7 a b)) i x8) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
                       (nat_lit 0)))) (@Prod.snd (Fin capture) x7 (@Prod.mk (Fin capture) x7 x10 x11))) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (@Eq ℤ ((fun (i : x7) => @ite Int (@Membership.mem x7 (Finset x7) (@SetLike.instMembership
                       (Finset x7) x7 (@Finset.instSetLike x7)) x8 i) (@Finset.decidableMem x7 (fun (a b : x7) => Classical.propDecidable (@Eq x7 a b)) i x8) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@OfNat.ofNat Int
                       (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Prod.snd (Fin capture) x7 (@Prod.mk (Fin capture) x7 x10 x11))) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        have q15 := @ieval._proof_1 I (fixed ℤ) (blink s) (isnd (ipair qi1 i))
                        have q31 := fun (q16 : ShelfModel.Stage) => have q29 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 I q17) => have q27 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Finset (q17 (q19.run i)))
                          (q21 : Rep q19.stage s q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q18 q19) :);
                          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q22 (@Transfer.tr_std q19.stage Type ℤ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q20 q22 q21 :); have q26 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                          (fun ρ => ρ.1.2 → ℤ) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => fun (x10 : ρ.1.2) => @ite ℤ (x10 ∈ ρ.2) (@Finset.decidableMem ρ.1.2 (fun a b => Classical.propDecidable (a = b)) x10 ρ.2) 1 0)
                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) s) (IV I) (fun i => ⟨⟨PUnit.unit, q17
                          (q19.run i)⟩, q20 i⟩) q25 q24 :); (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ I _ q17
                          (@Transfer.Prog.models_empty q16) q18)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q29 :)
                        have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q58 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
                          (q6 : Rep q4.stage s q5) => have q56 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage (QN 505000000) q7) => have q54 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Fin (q7 (q9.run i)))
                          (q11 : Rep q9.stage qi1 q10) => have q52 := (fun (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → q2 (q4.run (q9.run (q12.run i)))) (q14 : Rep q12.stage i q13) =>
                          have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
                          (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q3 q4) q9) q12)) (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q5 q6 q9) q12)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                          (fun i => q2 (q4.run (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
                          (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q33 (@Transfer.tr_std q12.stage Type ℤ) :); have q35 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I
                          (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℤ)) (blink s)
                          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q9.run (q12.run i)))⟩, ℤ⟩) (fun (x25 : ShelfModel.Sample) => fun (x26 : q2 (q4.run (q9.run (q12.run x25)))) => @ite ℤ (x26 ∈ q5 (q9.run (q12.run x25))) (@Finset.decidableMem (q2
                          (q4.run (q9.run (q12.run x25)))) (fun a b => Classical.propDecidable (a = b)) x26 (q5 (q9.run (q12.run x25)))) 1 0) q34 q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q7
                          (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q8 q9) q12) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _
                          (fun ρ => Type) (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q7 (q9.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
                          (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q9.run (q12.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q9) q12) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin J) _ qi1 _
                          (fun i => q10 (q12.run i)) q39 (Rep.reidx q11 q12) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q13 q40 q14 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1
                          (HFin J) I qi1 i) _ q41 :); have q43 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj (HFin J) I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                          Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin J)) I) (ipair qi1 i) (fun i => ⟨⟨PUnit.unit, Fin (q7 (q9.run (q12.run i)))⟩, q2
                          (q4.run (q9.run (q12.run i)))⟩) (fun i => (q10 (q12.run i), q13 i)) q39 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (HFin J) I (ipair qi1 i)) _ q43 :);
                          have q45 := (@Transfer.Prog.models_push q12.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                          (Arr I (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℤ))
                          (blink s)) (isnd (ipair qi1 i)) (fun (x37 : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, q2 (q4.run (q9.run (q12.run x37)))⟩, ℤ⟩) (fun (x38 : q2
                          (q4.run (q9.run (q12.run x37)))) => @ite ℤ (x38 ∈ q5 (q9.run (q12.run x37))) (@Finset.decidableMem (q2 (q4.run (q9.run (q12.run x37)))) (fun a b => Classical.propDecidable (a = b)) x38 (q5 (q9.run
                          (q12.run x37)))) 1 0)) (fun i => (q10 (q12.run i), q13 i).2) q35 q44 :); have q46 := (Transfer.tr_eq _ _ (ieval (blink s) (isnd (ipair qi1 i))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q45)
                          (@Transfer.tr_std q12.stage ℤ 0) :); have q47 := (Transfer.tr_eq _ _ (ieval (blink s) (isnd (ipair qi1 i))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q45) (@Transfer.tr_std q12.stage ℤ 1) :); have q50 := (fun
                          (q48 : ShelfModel.Sample) => @q0 (q2 (q4.run (q9.run (q12.run q48)))) (q5 (q9.run (q12.run q48))) (q7 (q9.run (q12.run q48))) (q10 (q12.run q48)) (q13 q48) :); have q51 := (Transfer.finish _ _
                          (Transfer.tr_or _ _ _ _ q46 q47) q50 :); (Transfer.doneBase q12.stage _ q51 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q9) q52 :) :); (Transfer.discharge _ _ (HFin J) _ _
                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty _) q8)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
                          (@Transfer.tr_std q4.stage Type ℕ) q56 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                          (@Transfer.Prog.models_empty q1) q3)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
                        exact Transfer.doneClose _ _ q62); rename_i qc0; clear I blink_binary e s qc0 i; intro I s capture _ i); dsimp; split <;> simp
  · exact Or.inl (stamp_miss _ _ _ k)

set_option maxHeartbeats 4000000 in
theorem blink_valid (e : Seats I) (s) : Valid (stamp e (blink s)) := by
  intro i; rcases blink_binary e s i with h|h <;> (first
                                                   | (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := ieval (stamp e (blink s)) i
                                                      let q3 := fixed ℝ
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Tropic.Step.zero q5
                                                      let q7 := Q 503600000
                                                      let q9 : (Hy ℝ) := hintCast q2
                                                      let q10 := |q9|
                                                      let q11 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q12 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q13 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      let q14 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q13
                                                      have q15 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14
                                                      have q16 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q12 q15
                                                      have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q9) (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 q9) q16
                                                      have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q19 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      let q20 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11
                                                      let q21 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q11
                                                      have q22 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 q20 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q13) q21 (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q18 q12 q19
                                                      let q24 : (Hy ℝ) := hintCast |q2|
                                                      let q25 : (Hy ℝ) := hintCast (hnatCast cap)
                                                      have q26 := Tropic.Op.aliasEq q5 q24 q10 (Cash.NSARules.int_abs q2)
                                                      have q27 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q13
                                                      have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
                                                      have q29 := Tropic.X.NF.scale q5 q10 q24 q14 q14 0 1 0 0 (@Eq.refl Bool true) q26 (Tropic.X.NF.atom q5 q10) q28
                                                      let q30 : (Hy ℝ) := hnatCast (QN 503600000)
                                                      have q31 := Tropic.Op.aliasEq q5 q25 q30 (Cash.NSARules.int_nat cap)
                                                      let q32 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q33 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q32
                                                      have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
                                                      let q35 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q32
                                                      have q36 := Tropic.X.NF.scale q5 q30 q25 q35 q35 0 1 0 0 (@Eq.refl Bool true) q31 (Tropic.X.NF.atom q5 q30) q34
                                                      have q37 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q38 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14
                                                      let q39 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q32
                                                      have q40 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q14 q35 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q14 q37 q38
                                                      have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q24 q25) q29 q36 q40
                                                      have q46 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q21
                                                      have q47 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q48 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39
                                                      have q49 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q14 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q13) (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) q39 q47 q48
                                                      have q50 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q49 q46
                                                      have q51 := Tropic.Op.aliasEq q5 (hintCast 0) q6 Cash.NSARules.int_zero
                                                      have q52 := @Cash.Proof.mzr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)))
                                                      have q53 := Tropic.X.NF.scale q5 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q51 rfl q52
                                                      have q54 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q21
                                                      have q55 := Tropic.X.NF.sub q5 q9 (hintCast 0) (Tropic.Op.sub q5 q9 (hintCast 0)) q21 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q21 (Tropic.Op.subRow q5 q9 (hintCast 0))
                                                        (Tropic.X.NF.atom q5 q9) q53 q54
                                                      have q56 := Tropic.X.Map.eq q5 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q2 0
                                                      have q57 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q9 (hintCast 0))) q56 h
                                                      have q58 := Tropic.X.D.good _ _ q7 _ _ _ q55 (Tropic.Step.of_zero _ _ true q57)
                                                      have q59 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q60 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q61 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35
                                                      let q62 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)))
                                                      have q63 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 q62 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q35 q60 q61
                                                      have q64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q30 q7) (Tropic.X.NF.atom q5 q30) (Tropic.X.NF.atom q5 q7) q63
                                                      have q65 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q30 q7) (@QN_cast _))
                                                      have q66 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q20 q62
                                                      have q67 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q20 q62)
                                                      have q68 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q66 q67
                                                      have q69 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q5 true q7 q21 q20 q58 q59) (Tropic.X.D.good _ _ q7 _ _ _ q64 q65) q68
                                                      have q70 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q62
                                                      have q71 := @Cash.Proof.right0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q20 q62 q21 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q62 q59 q70
                                                      have q72 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q21 q35 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q20 q62) (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) q62 q62 q37 q71 q70
                                                      have q79 := fun (q77 : Tropic.Good q5 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _))
                                                        (Tropic.Step.of_zero q5 q7 true q77)
                                                      let q81 := Tropic.Op.neg q5 q9
                                                      have q83 := Tropic.X.NF.sub _ q6 _ _ (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q9) rfl (Tropic.X.NF.atom q5 q9) q12
                                                      have q84 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q59 q15
                                                      have q85 := Tropic.X.NF.sub q5 q10 q81 (Tropic.Op.sub q5 q10 q81) q14 q20 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 q21) (Tropic.Op.subRow q5 q10 q81)
                                                        (Tropic.X.NF.atom q5 q10) q83 q84
                                                      have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q18 q59 q19
                                                      have q88 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q20
                                                      have q89 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q13) q20 (@Cash.Proof.node (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5) q39 q14) q39 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q20) q49 q88
                                                      have q90 := Tropic.X.D.good _ _ q7 _ _ _ q55 (Tropic.Step.of_zero _ _ false q57)
                                                      have q91 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q21 q62
                                                      have q92 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q21 q62)
                                                      have q93 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q91 q92
                                                      have q94 := Tropic.X.D.plus _ _ _ _ _ _ q90 (Tropic.X.D.good _ _ q7 _ _ _ q64 q65) q93
                                                      have q95 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q12 q70
                                                      have q96 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q39 q20 q35 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q21 q62) (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) q62 q62 q37 q95 q70
                                                      have q100 := fun (q1 : ¬|q2| ≤ hnatCast cap) => have q44 := (fun (q42 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q24 q25)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                                                        (@Tropic.Step.sign_cover q5 _ q42)) :); have q45 := (Tropic.X.D.good _ _ q7 _ _ _ q41 (Classical.byContradiction q44) :); have q76 := (fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q7
                                                        (Tropic.Op.sub q5 q10 q9)) => have q23 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q17 q8) q22 :); have q73 := (Tropic.X.D.plus _ _ _ _ _ _
                                                        (Tropic.X.D.plus _ _ _ _ _ _ q23 q45 q50) q69 q72 :); have q74 := (Tropic.X.D.doneNeg _ _ _ _ _ q73 (Tropic.X.NF.atom q5 q7) q60 :); (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7)
                                                        (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _)) q74 :) :); have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q79 :); have q82 := (Tropic.Step.of_zero _
                                                        (Tropic.Op.sub q5 q10 q81) true (Tropic.Op.maxComp q5 q9 q81 q80) :); have q87 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q85 q82) q86 :);
                                                        have q97 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q87 q45 q89) q94 q96 :); have q98 := (Tropic.X.D.doneNeg _ _ _ _ _ q97 (Tropic.X.NF.atom q5 q7) q60 :);
                                                        (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _)) q98 :)
                                                      exact Classical.byContradiction q100)
                                                   | (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := ieval (stamp e (blink s)) i
                                                      let q3 := fixed ℝ
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Tropic.Step.zero q5
                                                      let q7 := Q 503600000
                                                      let q9 := Tropic.Step.one q5
                                                      have q11 := fun (q8 : ¬Tropic.Good q5 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                      have q12 := Tropic.X.D.good _ _ q7 _ q9 _ (Tropic.X.NF.one q5) (Classical.byContradiction q11)
                                                      let q14 := Tropic.Step.two q5
                                                      let q15 : (Hy ℝ) := hintCast q2
                                                      let q16 := |q15|
                                                      have q17 := @Iff.mp _ (¬Tropic.Cmp q5 q14 q7 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                      have q18 := Tropic.X.D.small _ true _ true q9 _ (Tropic.X.NF.one q5) q17
                                                      have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q20 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q22 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      let q23 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q22
                                                      have q24 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q23
                                                      have q25 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q21 q24
                                                      have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q16 q15) (Tropic.X.NF.atom q5 q16) (Tropic.X.NF.atom q5 q15) q25
                                                      have q27 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q28 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      let q29 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q20
                                                      let q30 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q22
                                                      let q31 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q20
                                                      have q32 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q23 q29 q30 q31 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q27 q21 q28
                                                      let q34 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q35 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q30
                                                      have q36 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q30) q31
                                                      have q37 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q35 q36
                                                      let q39 : (Hy ℝ) := hintCast |q2|
                                                      let q40 : (Hy ℝ) := hintCast (hnatCast cap)
                                                      have q41 := Tropic.Op.aliasEq q5 q39 q16 (Cash.NSARules.int_abs q2)
                                                      have q42 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q22
                                                      have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
                                                      have q44 := Tropic.X.NF.scale q5 q16 q39 q23 q23 0 1 0 0 (@Eq.refl Bool true) q41 (Tropic.X.NF.atom q5 q16) q43
                                                      let q45 : (Hy ℝ) := hnatCast (QN 503600000)
                                                      have q46 := Tropic.Op.aliasEq q5 q40 q45 (Cash.NSARules.int_nat cap)
                                                      let q47 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q45 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q48 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q47
                                                      have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
                                                      let q50 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q47
                                                      have q51 := Tropic.X.NF.scale q5 q45 q40 q50 q50 0 1 0 0 (@Eq.refl Bool true) q46 (Tropic.X.NF.atom q5 q45) q49
                                                      have q52 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q53 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q23
                                                      have q54 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q47) q23 q50 (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) q23 q52 q53
                                                      have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q39 q40) q44 q51 q54
                                                      have q60 := Tropic.Op.aliasEq q5 (hintCast 1) q9 Cash.NSARules.int_one
                                                      have q61 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q62 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                                      let q63 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                      have q64 := Tropic.X.NF.scale q5 q9 (hintCast 1) q63 q63 0 1 0 0 rfl q60 (Tropic.X.NF.one q5) q62
                                                      have q65 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q66 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31
                                                      have q67 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q31 q63 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q31 q65 q66
                                                      have q68 := Tropic.X.NF.sub q5 q15 (hintCast 1) (Tropic.Op.sub q5 q15 (hintCast 1)) q31 q63 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q31) (Tropic.Op.subRow q5 q15
                                                        (hintCast 1)) (Tropic.X.NF.atom q5 q15) q64 q67
                                                      have q69 := Tropic.X.Map.eq q5 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal q2 1
                                                      have q70 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q15 (hintCast 1))) q69 h
                                                      have q71 := Tropic.X.D.good _ _ q7 _ _ _ q68 (Tropic.Step.of_zero _ _ true q70)
                                                      have q72 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q73 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q31 q63 q29 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q65 q72 q28
                                                      have q74 := Tropic.X.D.negate q5 true q7 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q31) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q29) q71 q73
                                                      have q75 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q76 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q50
                                                      let q77 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)))
                                                      have q78 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q50 q77 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q50 q75 q76
                                                      have q79 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q45 q7) (Tropic.X.NF.atom q5 q45) (Tropic.X.NF.atom q5 q7) q78
                                                      have q80 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q45 q7) (@QN_cast _))
                                                      have q81 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q50
                                                      have q82 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q29 q77
                                                      let q83 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q29 q77
                                                      have q84 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q50) q83
                                                      have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q81 q82 q84
                                                      have q86 := Tropic.X.D.plus _ _ _ _ _ _ q74 (Tropic.X.D.good _ _ q7 _ _ _ q79 q80) q85
                                                      have q87 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q23
                                                      have q88 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63
                                                      have q89 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q52 q88
                                                      have q90 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q89 q87
                                                      have q91 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q23) q83
                                                      have q92 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q90 q91
                                                      have q93 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q94 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q30 q63 q23 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q65 q93 q28
                                                      have q95 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q77
                                                      have q96 := @Cash.Proof.right0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q29 q77 q31 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q77 q72 q95
                                                      have q97 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q30) q31 (@Cash.Proof.node (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5) q63 q23) q83 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q77 q77 q94 q96 q95
                                                      have q104 := fun (q102 : Tropic.Good q5 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _))
                                                        (Tropic.Step.of_zero q5 q7 true q102)
                                                      let q106 := Tropic.Op.neg q5 q15
                                                      have q108 := Tropic.X.NF.sub _ q6 _ _ (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q15) rfl (Tropic.X.NF.atom q5 q15) q21
                                                      have q109 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q72 q24
                                                      have q110 := Tropic.X.NF.sub q5 q16 q106 (Tropic.Op.sub q5 q16 q106) q23 q29 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q23 q31) (Tropic.Op.subRow q5 q16 q106)
                                                        (Tropic.X.NF.atom q5 q16) q108 q109
                                                      have q111 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q27 q72 q28
                                                      have q113 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q30
                                                      have q114 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q30) q29
                                                      have q115 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q113 q114
                                                      have q116 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q23
                                                      have q117 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34
                                                      have q118 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q52 q117
                                                      have q119 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q118 q116
                                                      let q120 := @Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 q77
                                                      have q121 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q23) q120
                                                      have q122 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q119 q121
                                                      have q123 := Tropic.X.D.good _ _ q7 _ _ _ q68 (Tropic.Step.of_zero _ _ false q70)
                                                      have q124 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q50
                                                      have q125 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 q77
                                                      have q126 := @Cash.Proof.aj (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q34 q50) q120
                                                      have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q124 q125 q126
                                                      have q128 := Tropic.X.D.plus _ _ _ _ _ _ q123 (Tropic.X.D.good _ _ q7 _ _ _ q79 q80) q127
                                                      have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q19 q93 q28
                                                      have q130 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q21 q95
                                                      have q131 := @Cash.Proof.both (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q63 q30) q29 (@Cash.Proof.node (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5) q34 q23) q120 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q77 q77 q129 q130 q95
                                                      have q135 := fun (q1 : ¬|q2| ≤ hnatCast cap) => have q58 := (fun (q56 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q39 q40)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ _ _)
                                                        (@Tropic.Step.sign_cover q5 _ q56)) :); have q59 := (Tropic.X.D.good _ _ q7 _ _ _ q55 (Classical.byContradiction q58) :); have q101 := (fun (q13 : ¬Tropic.Cmp q5 q14 q7
                                                        (Tropic.Op.sub q5 q16 q15)) => have q33 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q26 q13) q32 :); have q38 := (Tropic.X.D.plus _ _ _ _ _ _
                                                        (Tropic.X.D.negate _ _ _ _ _ q18 q19) q33 q37 :); have q98 := (Tropic.X.D.plus _ _ _ _ _ _ q38 (Tropic.X.D.plus _ _ _ _ _ _ q59 q86 q92) q97 :);
                                                        have q99 := (Tropic.X.D.doneNeg _ _ _ _ _ q98 (Tropic.X.NF.atom q5 q7) q75 :); (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _
                                                        (@Q_large _)) q99 :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q104 :); have q107 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q16 q106) true
                                                        (Tropic.Op.maxComp q5 q15 q106 q105) :); have q112 := (Tropic.X.D.negate q5 true q7 (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q23 q31) (@Cash.Proof.node (NSA.Obj.El q3)
                                                        (Tropic.X.NF.setup q5) q30 q29) (Tropic.X.D.good _ _ q7 _ _ _ q110 q107) q111 :); have q132 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q12 q112 q115)
                                                        (Tropic.X.D.plus _ _ _ _ _ _ q59 q128 q122) q131 :); have q133 := (Tropic.X.D.doneNeg _ _ _ _ _ q132 (Tropic.X.NF.atom q5 q7) q75 :);
                                                        (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Q_large _)) q133 :)
                                                      exact Classical.byContradiction q135))

/-- Replicate bit set in live bank. -/
def shelf (e : Seats I) (s : HFinset I) : Reads := marks live (stamp e (blink s)) N

theorem shelf_at (e : Seats I) (s j i) :
    ipair live (e (ipair j i)) ∈ shelf e s ↔ i ∈ s := by
  simp [shelf,marks_mem]
  (suffices q0 : ∀ {x6 : Type}, ∀ (x7 : Finset x6), ∀ (x8 : x6), ∀ (capture : ℕ), ∀ (x10 : ℕ), ∀ (x11 : Fin x10 × x6 ↪ Fin capture), ∀ (x12 : Fin x10), @Iff (@And (@Eq ℤ ((fun (i : x6) => @ite Int (@Membership.mem x6 (Finset x6)
     (@SetLike.instMembership (Finset x6) x6 (@Finset.instSetLike x6)) x7 i) (@Finset.decidableMem x6 (fun (a b : x6) => Classical.propDecidable (@Eq x6 a b)) i x7) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@OfNat.ofNat Int
     (nat_lit 0) (@instOfNat (nat_lit 0)))) x8) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) ((DFunLike.coe x11 (x12, x8)).val < capture)) (x8 ∈ x7) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q20 := ProdObj (HFin J) I
      have q50 := fun (q35 : ShelfModel.Stage) => have q48 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q35 I q36) => have q46 := (fun (q38 : Reidx q35) (q39 : (i : ShelfModel.Sample) → Finset (q36 (q38.run i)))
        (q40 : Rep q38.stage s q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q41 (@Transfer.tr_std q38.stage Type ℤ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset I) _ s _ q39 q41 q40 :); have q45 := (@Transfer.Prog.fits q38.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → ℤ) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) => fun (x10 : ρ.1.2) => @ite ℤ
        (x10 ∈ ρ.2) (@Finset.decidableMem ρ.1.2 (fun a b => Classical.propDecidable (a = b)) x10 ρ.2) 1 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty I) s) (IV I) (fun i => ⟨⟨PUnit.unit, q36 (q38.run i)⟩, q39 i⟩) q44 q43 :); (Transfer.doneBase q38.stage _ q45 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q35 _ _ _ _
        (@Transfer.Prog.models_push q35 (PUnit.{1}) _ q4 _ I _ q36 (@Transfer.Prog.models_empty q35) q37)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q48 :)
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q93 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Finset (q2 (q5.run i))) (q7 : Rep q5.stage s q6) =>
        have q91 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run i))) (q10 : Rep q8.stage i q9) => have q89 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q8.stage (QN 506000000) q11) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q11 (@Transfer.Prog.models_empty q8.stage) q12 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q87 := (fun
        (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q8.stage (QN 505000000) q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q13 (@Transfer.Prog.models_empty q8.stage) q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin J) _ (fun i => Fin (q13 i)) (@Transfer.Prog.models_empty q8.stage) q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q5.run (q8.run i))) q17 (Rep.reidx (Rep.reidx q3 q5) q8) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin (q13 i) × q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q19 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _
        (fun i => Fin (q11 i)) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q24 :); have q86 := (fun (q26 : Reidx q8.stage) (q27 : (i : ShelfModel.Sample) → Fin (q13 (q26.run i)) × q2 (q5.run (q8.run
        (q26.run i))) ↪ Fin (q11 (q26.run i))) (q28 : Rep q26.stage e q27) => have q84 := (fun (q29 : Reidx q26.stage) (q30 : (i : ShelfModel.Sample) → Fin (q13 (q26.run (q29.run i)))) (q31 : Rep q29.stage j q30) => have q32 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q26) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q5.run (q8.run (q26.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q33 (@Transfer.tr_std q29.stage Type ℤ) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q6 (q8.run
        (q26.run (q29.run i)))) q33 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q6 q7 q8) q26) q29) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q51 :);
        have q53 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty I) (fixed ℤ)) (blink s) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q26.run (q29.run i))))⟩, ℤ⟩) (fun (x44 : ShelfModel.Sample) => fun (x45 : q2 (q5.run (q8.run (q26.run (q29.run x44))))) => @ite ℤ
        (x45 ∈ q6 (q8.run (q26.run (q29.run x44)))) (@Finset.decidableMem (q2 (q5.run (q8.run (q26.run (q29.run x44))))) (fun a b => Classical.propDecidable (a = b)) x45 (q6 (q8.run (q26.run (q29.run x44))))) 1 0) q34 q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q9 (q26.run (q29.run i))) q53 (Rep.reidx (Rep.reidx q10 q26) q29) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℤ)
        (blink s) i) _ q54 :); have q56 := (Transfer.tr_eq _ _ (ieval (blink s) i) _ _ _ q55 (@Transfer.tr_std q29.stage ℤ 1) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q11 (q26.run (q29.run i)))
        (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q12 q26) q29) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q13 (q26.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage)
        (Rep.reidx (Rep.reidx q14 q26) q29) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin J) _ (fun i => Fin (q13 (q26.run (q29.run i))))
        (@Transfer.Prog.models_empty q29.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q5.run (q8.run (q26.run (q29.run i))))) q60 q32 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q20 _ (fun i => Fin (q13 (q26.run (q29.run i))) × q2 (q5.run (q8.run (q26.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q11 (q26.run (q29.run i)))) q63 (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2)
        (Patch q20 Bank) _ e _ (fun i => q27 (q29.run i)) q64 (@Rep.reidx _ _ _ e q27 q28 q29) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin J) _ j _ q30 q61 q31 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ i _ (fun i => q9 (q26.run (q29.run i))) q66 (Rep.reidx (Rep.reidx q10 q26) q29) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin J) I j i) _ q67 :);
        have q69 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ↪ ρ.2)) (fun ρ => ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q20 Bank)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q20) Bank) e) (ipair j i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q13 (q26.run (q29.run i))) × q2 (q5.run
        (q8.run (q26.run (q29.run i))))⟩, Fin (q11 (q26.run (q29.run i)))⟩, q27 (q29.run i)⟩) (fun i => (q30 i, q9 (q26.run (q29.run i)))) q65 q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q20 Bank e
        (ipair j i)) _ q69 :); have q71 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin N) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N) (Patch.eval e (ipair j i))
        (fun i => ⟨PUnit.unit, q11 (q26.run (q29.run i))⟩) (fun i => DFunLike.coe (q27 (q29.run i)) (q30 i, q9 (q26.run (q29.run i)))) q57 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N (Patch.eval e
        (ipair j i))) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (Patch.eval e (ipair j i))) _ (fun i => (DFunLike.coe (q27 (q29.run i)) (q30 i, q9 (q26.run (q29.run i)))).val)
        (@Transfer.Prog.models_empty q29.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q11 (q26.run (q29.run i))) q73 (Rep.reidx (Rep.reidx q12 q26) q29) :);
        have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q9 (q26.run (q29.run i))) q51 (Rep.reidx (Rep.reidx q10 q26) q29) :);
        have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q76 :); have q78 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_and _ _ _ _ q56 q75) q77 :);
        have q82 : (∀ (q79 : ShelfModel.Sample), @Iff (@And (@Eq ℤ ((fun (i : q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q5) q8) q26) q29 q79))))) => @ite Int (@Membership.mem (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q5) q8) q26) q29 q79))))) (Finset (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q5) q8) q26) q29 q79)))))) (@SetLike.instMembership (Finset (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q5) q8) q26) q29 q79)))))) (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q5) q8) q26) q29 q79))))) (@Finset.instSetLike (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage
          (@Reidx.stage q1 q5) q8) q26) q29 q79))))))) (q6 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q8) q26) q29 q79)))) i)
          (@Finset.decidableMem (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q8) q26) q29 q79))))) (fun
          (a b : q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q8) q26) q29 q79))))) => Classical.propDecidable
          (@Eq (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q8) q26) q29 q79))))) a b)) i (q6 (@Reidx.run
          (@Reidx.stage q1 q5) q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q8) q26) q29 q79))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
          (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (q9 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q8) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q8) q26) q29 q79)))) 1) ((DFunLike.coe (q27
          (q29.run q79)) (q30 q79, q9 (q26.run (q29.run q79)))).val < q11 (q26.run (q29.run q79)))) (q9 (q26.run (q29.run q79)) ∈ q6 (q8.run (q26.run (q29.run q79))))) := (fun (q79 : ShelfModel.Sample) => let q80 := (q26.run
        (q29.run q79) :); (@q0 (q2 (q5.run (q8.run q80))) (q6 (q8.run q80)) (q9 q80) (q11 q80) (q13 q80) (q27 (q29.run q79)) (q30 q79) :) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q78 q82) :) :); (Transfer.discharge _ _
        (HFin J) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ q13 q14 q26))) q84 :) :); (Transfer.discharge _ _
        (Seats I) _ _ q25 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q89 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q3 q5) q91 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q93 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :)
      exact Transfer.doneClose _ _ q97); clear I shelf_at e s j i; intro I s i capture capture e j); simp

theorem blink_price (e : Seats I) (s b f i) :
    sign plus * ((jump f).val * stamp e (quant (indicator s (sign b))) i) =
      sign b * ((launch f).val * stamp e (blink s) i) := by
  rcases bank_cases e i with ⟨j,k,rfl⟩|h
  · classical
    simp only [sign_plus,one_mul,stamp_hit]
    rw [show isnd (ipair j k) = k by simp,quant_apply,
      show indicator s (sign b) k = if k ∈ s then sign b else 0 by
        generalize sign b = x; (suffices q0 : ∀ {x9 : Type}, ∀ (x10 : Finset x9), ∀ (x11 : ℝ), ∀ (x12 : x9), @Eq ℝ ((fun i => if i ∈ x10 then x11 else 0) x12) (@ite ℝ (x12 ∈ x10) (Classical.propDecidable (x12 ∈ x10)) x11 0) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q9 := fixed ℝ
                                   have q21 := @ite_internal q9 (k ∈ s) (Classical.propDecidable (k ∈ s)) x 0
                                   have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i)))
                                     (q6 : Rep q4.stage s q5) => have q36 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage x q7) => have q34 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)))
                                     (q12 : Rep q10.stage k q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                     (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :);
                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ x _ (fun i => q7 (q10.run i)) q14 (Rep.reidx q8 q10) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@indicator._proof_1 I s x) _ q15 :);
                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) q13 (@Transfer.tr_std q10.stage Type ℝ) :); have q18 := (@Transfer.Prog.models_push q10.stage
                                     ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I q9) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                     Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q9) (indicator s x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, ℝ⟩) (fun i i_1 => if i_1 ∈ q5 (q10.run i) then q7
                                     (q10.run i) else 0) q17 q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ k _ q11 q18 q12 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q9
                                     (indicator s x) k) _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => ℝ) (@Transfer.Prog.models_empty q10.stage)
                                     (@Transfer.tr_std q10.stage Type ℝ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ k _ q11 q14 q12 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :);
                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (k ∈ s)) _ (fun i => q11 i ∈ q5 (q10.run i)) q22 (Transfer.rep_truthData _ _ q24) :);
                                     have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ x _ (fun i => q7 (q10.run i)) q25 (Rep.reidx q8 q10) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ 0 _ (fun i =>
                                     0) q26 (@Transfer.tr_std q10.stage ℝ 0) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q9 (truthData (k ∈ s)) x 0) _ q27 :); have q29 := (Transfer.tr_eq _ _ (ieval
                                     (indicator s x) k) _ _ _ q20 (Transfer.rep_rewrite _ _ _ q21 _ _ q28) :); have q32 := (fun (q30 : ShelfModel.Sample) => @q0 (q2 (q4.run (q10.run q30))) (q5 (q10.run q30)) (q7 (q10.run q30)) (q11 q30) :);
                                     (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q29 q32) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q4.stage Type ℝ) q36 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q40 :)
                                   exact Transfer.doneClose _ _ q42); clear I blink_price e s k x; intro I s x k); simp,
      show blink s k = if k ∈ s then 1 else 0 by (suffices q0 : ∀ {x8 : Type}, ∀ (x9 : Finset x8), ∀ (x10 : x8), @Eq ℤ ((fun i => if i ∈ x9 then 1 else 0) x10) (@ite ℤ (x10 ∈ x9) (Classical.propDecidable (x10 ∈ x9)) (@OfNat.ofNat ℤ
                                                    (nat_lit 1) One.toOfNat1) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q25 := fun (q10 : ShelfModel.Stage) => have q23 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 I q11) => have q21 := (fun (q13 : Reidx q10)
                                                       (q14 : (i : ShelfModel.Sample) → Finset (q11 (q13.run i))) (q15 : Rep q13.stage s q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                       (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q12 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                       (fixed ℤ) _ (fun i => ℤ) q16 (@Transfer.tr_std q13.stage Type ℤ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :);
                                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ q14 q16 q15 :); have q20 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                                                       (fun ρ => ρ.1.2 → ℤ) (fun ρ i => if i ∈ ρ.2 then 1 else 0) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty I) s) (IV I) (fun i => ⟨⟨PUnit.unit, q11 (q13.run i)⟩, q14 i⟩) q19 q18 :); (Transfer.doneBase q13.stage _ q20 :) :);
                                                       (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _ (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ I _ q11
                                                       (@Transfer.Prog.models_empty q10) q12)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q23 :)
                                                     have q32 := @ite_internal (fixed ℤ) (k ∈ s) (Classical.propDecidable (k ∈ s)) 1 0
                                                     have q33 := @icond._proof_1 (fixed ℤ) (truthData (k ∈ s)) 1 0
                                                     have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q49 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset
                                                       (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q47 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run (q7.run i))) (q9 : Rep q7.stage k q8) =>
                                                       have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _
                                                       (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q4) q7)) (@Rep.reidx _ _ _ s q5 q6 q7)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q28 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q27 (@Transfer.tr_std q7.stage Type ℤ) :); have q29 := (@Transfer.Prog.models_push q7.stage
                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (fixed ℤ)) (blink s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, ℤ⟩) (fun i i_1 =>
                                                       if i_1 ∈ q5 (q7.run i) then 1 else 0) q28 q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ k _ q8 q29 q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@ieval._proof_1 I (fixed ℤ) (blink s) k) _ q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ)
                                                       (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type ℤ) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q5
                                                       (q7.run i)) q27 (Rep.reidx q6 q7) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ k _ q8 q35 q9 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                       ρ.2 ∈ ρ.1.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (k ∈ s)) _ (fun i => q8 i ∈ q5 (q7.run i)) q34
                                                       (Transfer.rep_truthData _ _ q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℤ) _ 1 _ (fun i => 1) q38 (@Transfer.tr_std q7.stage ℤ 1) :);
                                                       have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℤ) _ 0 _ (fun i => 0) q39 (@Transfer.tr_std q7.stage ℤ 0) :); have q41 := (Transfer.rep_rewrite _ _ _ q32 _ _
                                                       (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q40) :); have q42 := (Transfer.tr_eq _ _ (ieval (blink s) k) _ _ _ q31 q41 :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                       (q7.run q43))) (q5 (q7.run q43)) (q8 q43) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q47 :) :);
                                                       (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
                                                     exact Transfer.doneClose _ _ q53); clear I blink_price e s k; intro I s k); simp]
    split
    · have d : (δz : ℝˢ) = δ := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                    let q4 : (Hy ℝ) := hintCast (hnatCast (QN 503500000))
                                    let q5 := Q 503500000
                                    let q6 := Tropic.Op.sub q3 q4 q5
                                    have q7 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q8 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1)
                                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                    have q9 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q7 q8
                                    have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast (QN 503500000)) q5) (Tropic.X.NF.atom q3 (hnatCast (QN 503500000))) (Tropic.X.NF.atom q3 q5) q9
                                    have q11 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q5) (@QN_cast _))
                                    have q12 := Tropic.Op.aliasEq q3 q4 (hnatCast (QN 503500000)) (Cash.NSARules.int_nat (QN 503500000))
                                    have q13 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                    have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 (@Eq.refl Bool true)
                                    have q15 := Tropic.X.NF.scale q3 (hnatCast (QN 503500000)) q4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000))
                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000))
                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q12 (Tropic.X.NF.atom q3 (hnatCast (QN 503500000))) q14
                                    have q16 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q5) q15 (Tropic.X.NF.atom q3 q5) q9
                                    have q17 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q11) q16
                                    have q18 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q5) (@QN_cast _))
                                    have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                    have q20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q21 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q7 q20 q19
                                    have q22 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q10 q18) q21
                                    have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (QN 503500000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                                      (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q25 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q23 q24 q19
                                    have q26 := Tropic.Step.sign_zero _ _ q17 (Tropic.X.D.doneNeg _ _ _ _ _ q22 q16 q25)
                                    have q27 := @Iff.mpr _ (Tropic.Good q3 false false q6) (Tropic.Op.eqSub q3 q4 q5) q26
                                    exact Classical.byContradiction (fun (q1 : ¬hintCast δz = δ) => q1 q27))
      rcases signs b with rfl|rfl <;>
        simp [jump_gain,d,show δ ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Q 503500000
                                         have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                           (Tropic.Step.of_zero q4 q5 true q2)
                                         have q8 := @Iff.mpr _ (¬Tropic.Good q4 false false q5) (Iff.refl (¬δ = 0)) q7
                                         exact Classical.byContradiction (fun (q1 : ¬δ ≠ 0) => q1 q8))]
    · simp
  · rw [stamp_miss _ _ _ h,stamp_miss _ _ _ h]; simp

namespace Deck

set_option maxHeartbeats 4000000 in
/-- Signed indicator field agrees with scaled base read (on
replicated set, corresponding sign); path linearity and Melt. -/
theorem Late.indicator_field {d : Deck E} {f} (l : d.Late f) (e : Seats I) (s b) :
    d.field e f (indicator s (sign b)) ≈ᵣ[aim G] (launch f).on (d.Y (shelf e s) b) := by
  have eq := l.plays.line_eq (stamp_valid e _) (blink_valid e s) (blink_price e s b f)
  refine (((l.plays.field _ _ _).trans eq).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     let q2 := Scale.v accuracy
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     let q8 := Q 503000000
                                                     have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q5 q8 true q7)
                                                     have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                     let q13 := Scale.v polish
                                                     let q14 := Scale.R.val (Scale.res G q13)
                                                     let q15 := Scale.R.val (Scale.res G q2)
                                                     let q17 := q2 - q15
                                                     let q18 := Tropic.Step.cost q5 q13
                                                     let q19 := q13 - q14
                                                     have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q21 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q17) (Tropic.fork q5 1 (fun h => q6) fun h => q15)) (Tropic.fork q5 3
                                                                                        (fun h => q2) (Tropic.fork q5 4 (fun h => q18) fun h => Tropic.Step.cost q5 q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q14) (Tropic.fork q5 7
                                                       (fun h => q13) fun h => Q 509000000)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q19) fun h => Q 510000000) (Tropic.fork q5 11 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
                                                     let q24 := Tropic.Step.two q5
                                                     have q25 := Tropic.spot_intro q5 q21 8 (Q 509000000) 11 rfl rfl
                                                     have q26 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                                                     have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q26)
                                                     have q32 := Tropic.spot_intro q5 q21 10 (Q 510000000) 11 rfl rfl
                                                     have q33 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q33)
                                                     have q35 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                                     have q36 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rightMark _ _ _ _ q35)
                                                     have q37 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                                     have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q32 q34 q11 _ q36 q37
                                                     have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl)
                                                     have q41 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                     have q44 := fun (q42 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                                     have q49 := fun (q39 : Tropic.Cmp q5 q24 q18 q6) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q39 q44 (Tropic.Mag.twoMark q5 q8) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _
                                                       (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q5 q21 _ 11 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.right _ _
                                                       (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q25 q27 q11 _ q47
                                                       (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :)
                                                     have q50 := Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q49) q44
                                                     have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q50
                                                       (@Tropic.Mag.leftMark q5 _ _ _ q35)
                                                     have q54 := fun (q31 : ¬Tropic.Cmp q5 (Scale.v G) q13 q6) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q31 q11 _ q51 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q52) :)
                                                     have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx G q13) (Classical.byContradiction q54)
                                                     have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q19) (@Iff.refl _) q55
                                                     have q57 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q40)
                                                     have q58 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl)
                                                     have q61 := fun (q30 : Tropic.Cmp q5 q24 q13 q19) => have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ (@Tropic.Mag.plus q5 q21 _ _
                                                       (@Tropic.Mag.weak q5 q21 _ q24 q18 _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44
                                                       (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q24 q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q30 q50
                                                       (@Tropic.Mag.twoMark q5 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q56
                                                       (Tropic.Step.cmp_link _ _ _ _ q30 q50) _ q59 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
                                                     have q62 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q61
                                                     have q66 := fun (q28 : ¬Tropic.Cmp q5 q24 q13 q14) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) q28 :);
                                                       have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q62 :);
                                                       have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q13 _ (@Tropic.Lin.radd q5 q21 q19 _ (@Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q14 _
                                                       (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (@Tropic.Op.subRow q5 q13 q14))) _ q63 :);
                                                       (Tropic.Lin.finish q5 q21 false q13 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) q64 0 (@Tropic.checked q5 q21 _ 11 rfl rfl) q50 :)
                                                     have q67 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q50
                                                     have q68 := Tropic.spot_intro q5 q21 5 (Tropic.Step.cost q5 q14) 11 rfl rfl
                                                     have q69 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 q14)
                                                     have q70 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q5 q14) q67 q69
                                                     have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q14 _ (@Tropic.spot_intro q5 q21 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 q14 (@Tropic.Mag.rootMark q5 _))) _ q70
                                                     have q72 := Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q24 q18 _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) q13 _
                                                       (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44 q69) _ (@Tropic.Mag.weak q5 q21 _ q24 q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q14 _
                                                       (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) (Classical.byContradiction q66) q50 q69))
                                                     have q73 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _ q72 (@Tropic.checked q5 q21 _ 11 rfl rfl)
                                                     have q74 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) q73
                                                     have q75 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                                                     have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q25 q27 q11 _ q74 q75
                                                     have q82 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 11 _ 11 rfl rfl) q6 _
                                                       (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 12 _ 11 rfl rfl) q2 _
                                                       (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 11 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                     have q84 := Tropic.spot_intro q5 q21 12 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                                     have q85 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 503000000))
                                                     have q88 := fun (q81 : ¬Tropic.Promo q5 true q6 q2) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q81 :);
                                                       have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))
                                                       (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q84 q85) :); (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                         (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 1
                                                                                                         (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                     have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                                     have q96 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (@Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) q15 _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q15)))
                                                     have q105 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                     have q107 := fun (q1 : ¬Grow (peak G) (aim G) 1) => have q16 := (fun (q12 : Tropic.Cmp q5 q14 q15 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q12) :);
                                                       have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@Scale.R.mod G (Scale.res G q2))
                                                       (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q80 := (fun (q23 : Tropic.Cmp q5 q24 q15 q2) => have q77 := (Tropic.Mag.plus _ _ _ _
                                                       (@Tropic.Mag.weak q5 q21 _ q8 q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                       (@Tropic.Step.cmp_link q5 q24 q15 q2 q23 (Tropic.Step.cmp_z _ _ _ _ q16)) (@Tropic.Mag.leftMark q5 _ q8 q14 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q21 _ q24 q15 _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q23 (Tropic.Step.cmp_z _ _ _ _ q16) q69) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q16 q11 _ q77 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q76 q78) :) :); have q90 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q80 (Tropic.Step.cmp_link _ q24 _ _ q89 q11) :); have q92 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                                                       have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) q3 q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q90)
                                                       (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q92) :);
                                                       have q94 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q93 :); have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q80 :);
                                                       have q101 := (fun (q95 : ¬Tropic.Cmp q5 q24 q15 q17) => have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) q95 :);
                                                       have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q97 (Tropic.Pack.spot (Nat.pow 11 0)) q98 :); (Tropic.Lin.finish q5 q21 false q15 true
                                                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                       (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot
                                                       (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q16) :) :); have q102 := (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q103 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q16 q11 :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                       have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q94 q102 _
                                                       (Tropic.Mag.plus _ _ _ _ q103 _ q104) q105 :); (Tropic.Mag.finish _ _ q106 :)
                                                     exact Classical.byContradiction q107))).trans ?_
  rw [line_run,Ray.Near,Gain.d2,shelf]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.d2 (run d live (stamp e (blink s)) b N) (Y d (marks live (stamp e (blink s)) N) b)
   let q3 := cash (launch f) G ^ 2 * q2
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Q 506000000
   let q8 := Scale.R.val (Scale.res G q7)
   let q9 := Tropic.Step.one q6
   let q10 := Scale.R.val q2
   have q11 := @Melt.eq _ qi1 _ _ _ _ (@melt _ qi1 _ _ _ _ _ l) live _ b (@blink_binary I e s)
   have q13 := fun (q4 : Tropic.Cmp q6 q8 q9 q10) => Iff.mp (@Iff.refl _) q11 (@Iff.mpr _ _ (@RTrop.grow G _ _ q2) q4)
   let q17 := Scale.v accuracy
   let q18 := Scale.R.val (Scale.res G q17)
   let q19 := Scale.R.val (cash (launch f) G ^ 2) * q10
   have q21 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
   have q22 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 509000000) q9) (@Iff.refl _) (Q_gap q21)
   have q23 := Tropic.Step.cmp_link q6 (Scale.v polish) (Q 509000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22)
   let q26 := Q 503000000
   let q27 := Q 505000000
   let q28 := Tropic.Step.cost q6 q18
   let q29 := Scale.R.val (cash (launch f) G) ^ 2
   let q30 := (launch f).val
   let q31 := Scale.R.val (Scale.res G q30)
   let q32 := q30 - q31
   let q33 := Tropic.Step.cost q6 q17
   let q34 := q17 - q18
   let q35 := q30 ^ 2
   let q36 : (Hy ℝ) := hnatCast J
   let q37 := q36 * q35
   let q38 := Tropic.Op.mul q6 q35 q27
   let q39 := q7 - q8
   have q40 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 1 q9 27 rfl rfl
   have q41 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q40)
   have q42 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q26) q27) q7) (Q 509000000)) (Scale.v G)) _ q41
   let q45 := Tropic.Step.two q6
   let q47 := Tropic.Step.zero q6
   have q49 := fun (q46 : Tropic.Good q6 false false q26) => @Iff.mp (0 < q26) (¬Tropic.Good q6 true true q26) (Tropic.Op.ltNot q6 q47 q26) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q26 true q46)
   have q52 := fun (q50 : Tropic.Good q6 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
   have q56 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 0 q28 27 rfl rfl
   have q61 := fun (q59 : Tropic.Good q6 false false q33) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
   have q66 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 17 q26 27 rfl rfl
   have q67 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q26 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q68 := Tropic.checked q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4
                                      (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7)
                                      fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Q 510000000)
     (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30) (Tropic.fork q6 20 (fun h =>
     Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) 27 rfl rfl
   have q70 := fun (q58 : Tropic.Cmp q6 q45 q33 q9) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) _ _ q40 q58 q61 (Tropic.Mag.rootMark q6 q45) :); have q63 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ q45 _ q41) _ q62 :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) _ q63 (@Tropic.checked q6 _ _ 27 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 17 q26 27 rfl rfl) _ _ q40 (@And.right _ _ (@QS_cmp _)) q49 q64 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q66 q67 q23 _ q65 q68 :); (Tropic.Mag.finish _ _ q69 :)
   have q72 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q8 (Scale.v G)) _ q41
   have q73 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 5 q29 27 rfl rfl
   have q74 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 4 q10 27 rfl rfl
   have q75 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 6 q19 27 rfl rfl
   have q80 := Tropic.X.G.upper q6 (XRTrop.residue G) q29 (XRTrop.val G (cash (launch f) G ^ 2 :)) (@Eq.refl Bool true)
   have q84 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q8 (Scale.v G))
   have q93 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q26) q27) q7) (Q 509000000)) (Scale.v G))
   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93)
   have q95 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q94)
   have q96 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 8 (Tropic.Step.cost q6 q27) 27 rfl rfl
   have q97 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
   have q98 := @Iff.mp _ (¬Tropic.Cmp q6 q26 q27 q9) (@Iff.refl _) (Q_gap q97)
   have q99 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                         (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                         (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 7 q27 27 rfl rfl
   have q100 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q26) q27) q7) (Q 509000000)) (Scale.v G))
   have q101 := Tropic.Mag.weak _ _ _ q45 _ _ q99 _ _ q96 (Tropic.Step.cost_lb q6 q27) (Tropic.Step.cmp_z _ _ _ _ q98) q100
   have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q96 q95) _ q101
   have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q40)) _ q102
   have q104 := Tropic.checked q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4
                                       (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7)
                                       fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Q 510000000)
     (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30) (Tropic.fork q6 20 (fun h =>
     Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))))) 27 rfl rfl
   have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q99 q98 q23 _ q103 q104
   have q106 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
   have q107 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q7 q9) (@Iff.refl _) (Q_gap q106)
   have q108 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 9 q7 27 rfl rfl
   have q109 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 10 (Tropic.Step.cost q6 q7) 27 rfl rfl
   have q110 := Tropic.Mag.weak _ _ _ q45 _ _ q108 _ _ q109 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q107) q100
   have q111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q7 _ (@Tropic.spot_intro q6 _ 10 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q7 q94)) _ q110
   have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q40)) _ q111
   have q113 := Tropic.checked q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4
                                       (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7)
                                       fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Q 510000000)
     (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30) (Tropic.fork q6 20 (fun h =>
     Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) 27 rfl rfl
   have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q108 q107 q23 _ q112 q113
   have q116 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q40)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q93))) _ (@Tropic.Mag.weak q6 _ _ q45 _ _ (@Tropic.spot_intro q6 _ 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 12 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q22) q100))
   have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 11 _ 27 rfl rfl) q22 q23 _ q116 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true))
   have q118 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q119 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q9) (@Iff.refl _) (Q_gap q118)
   have q120 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 _ 27 rfl rfl) _ _ q40 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q119) (@Tropic.Mag.rightMark q6 _ _ _ q93)
   have q121 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 13 (Q 510000000) 27 rfl rfl
   have q122 := Tropic.checked q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4
                                       (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7)
                                       fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Q 510000000)
     (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30) (Tropic.fork q6 20 (fun h =>
     Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) 27 rfl rfl
   have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q121 q119 q23 _ q120 q122
   have q130 := Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q70) q61
   let q135 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q138 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q136 q137
   have q139 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q17 q18) (Tropic.X.NF.atom q6 q17) (Tropic.X.NF.atom q6 q18) q138
   have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q142 q137
   have q155 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 2 q18 27 rfl rfl
   let q159 := Tropic.Mag.join q6 q26 q27
   let q160 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q159 q7) (Q 509000000)) (Scale.v G)
   have q161 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q160)
   have q162 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q161)
   have q163 := Tropic.Mag.marked _ _ _ _ _ q96 (Tropic.Mag.rightMark _ _ _ _ q162)
   have q164 := Tropic.Mag.plus _ _ _ _ q163 _ (@Tropic.Mag.weak q6 _ q160 q45 q27 _ q99 _ _ q96 (Tropic.Step.cost_lb q6 q27) (Tropic.Step.cmp_z _ _ _ _ q98) (@Tropic.Mag.twoMark q6 q160))
   have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q40)) _ q164
   have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q99 q98 q23 _ q165 q104
   have q167 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q160 _ (Tropic.Mag.ofOne _ _ _ q40)) _ (@Tropic.Mag.plus q6 _ q160 _ (@Tropic.Mag.marked q6 _ q160 q7 _ q109 (@Tropic.Mag.rightMark q6 q160 q159 q7
     (Tropic.Mag.leftMark _ _ _ _ q161))) _ (@Tropic.Mag.weak q6 _ q160 q45 q7 _ q108 _ _ q109 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q107) (@Tropic.Mag.twoMark q6 q160)))
   have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q108 q107 q23 _ q167 q113
   have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q160 _ (Tropic.Mag.ofOne _ _ _ q40)) _ (@Tropic.Mag.plus q6 _ q160 _ (@Tropic.Mag.marked q6 _ q160 _ _ (@Tropic.spot_intro q6 _ 12 _ 27 rfl rfl)
     (@Tropic.Mag.rightMark q6 q160 _ _ q161)) _ (@Tropic.Mag.weak q6 _ q160 q45 _ _ (@Tropic.spot_intro q6 _ 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 12 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q22)
     (@Tropic.Mag.twoMark q6 q160)))
   have q170 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 11 _ 27 rfl rfl) q22 q23 _ q169 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true))
   have q171 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q166 q168) q170
   have q172 := Tropic.Mag.joinOut _ _ _ _ q171 (@Tropic.Mag.forceOut q6 _ q160 _ q9 _ q40 _ _ q121 q119 q23 _ (@Tropic.Mag.weak q6 _ q160 _ _ _ q121 q9 _ q40 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q119) (@Tropic.Mag.rightMark q6 q160 _ _
     (Tropic.Mag.rootMark q6 q160))) q122)
   have q176 := fun (q173 : ¬Tropic.Cmp q6 (Scale.v G) q17 q9) => have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q173 q23 _ (@Tropic.Mag.weak q6 _ q160 q26 q17 _
     (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q9 _ q40 (@And.left _ _ (@QS_cmp _)) q130 (@Tropic.Mag.leftMark q6 q160 q26 q27 q162)) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q174) :)
   have q177 := Tropic.Op.impApp _ _ (@Scale.res_approx G q17) (Classical.byContradiction q176)
   have q178 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q34) (@Iff.refl _) q177
   have q184 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q185 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q186 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q184 q136 q185
   have q189 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q190 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q184 q189
   have q200 := Tropic.checked q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4
                                       (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7)
                                       fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Q 510000000)
     (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30) (Tropic.fork q6 20 (fun h =>
     Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot
     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) 27 rfl rfl
   have q205 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q160 q26 q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q9 _ q40 (@And.left _ _ (@QS_cmp _)) q130 (@Tropic.Mag.leftMark q6 q160 q26 q27 q162)) _
     (@Tropic.Mag.weak q6 _ q160 q45 q33 _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q70) q61 (@Tropic.Mag.twoMark q6 q160))
   have q206 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q160 _ q41) _ q205
   have q207 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) _ q206 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true))
   have q211 := fun (q204 : ¬Tropic.Cmp q6 (Scale.v G) q30 q9) => have q208 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 19 q30 27 rfl rfl) _ _ q40 (@And.right _ _ (@And.right _ _ (@launch_gain f)))
     (Tropic.Step.cmp_z _ _ _ _ q204) q207 :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 19 q30 27 rfl rfl) q204 q23 _ q208 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q209) :)
   have q212 := Tropic.Op.impApp _ _ (@Scale.res_approx G q30) (Classical.byContradiction q211)
   have q213 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q32) (@Iff.refl _) q212
   have q216 := Tropic.Mag.marked _ _ _ _ _ q96 (@Tropic.Mag.rightMark q6 _ q26 q27 (@Tropic.Mag.leftMark q6 _ q159 q8 (@Tropic.Mag.rootMark q6 _)))
   have q217 := Tropic.Mag.plus _ _ _ _ q216 _ (@Tropic.Mag.weak q6 _ _ q45 q27 _ q99 _ _ q96 (Tropic.Step.cost_lb q6 q27) (Tropic.Step.cmp_z _ _ _ _ q98) (@Tropic.Mag.twoMark q6 _))
   have q218 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q40)) _ q217
   have q219 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q99 q98 q23 _ q218 q104
   have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (Tropic.Mag.ofOne _ _ _ q40)) _ (@Tropic.Mag.marked q6 _ _ q8 _ (@Tropic.spot_intro q6 _ 20 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 _ q159 q8 (@Tropic.Mag.rootMark q6 _)))
   have q225 := fun (q223 : ¬Tropic.Cmp q6 (Scale.v G) q7 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q160 _ _ q172 (@Tropic.Mag.forceOut q6 _ q160 _ q9 _ q40 q7 _ q108 q223 q23 _ q167 q113))
   have q226 := Tropic.Op.impApp _ _ (@Scale.res_approx G q7) (Classical.byContradiction q225)
   have q227 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q39) (@Iff.refl _) q226
   have q231 := fun (q222 : Tropic.Promo q6 true q7 q39) => have q228 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q222) (Tropic.Step.cmp_z _ _ _ _ q107) :); have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 25 q39 27 rfl rfl) _ _ q40 q227 q228 _ (@Tropic.Mag.plus q6 _ q160 _ (@Tropic.Mag.strong q6 _ q160 q27 q9 _ q40 q7 _ q108 q107 q23) _ (@Tropic.Mag.weak q6 _ q160 q45 q7 _ q108 q39 _
     (@Tropic.spot_intro q6 _ 25 q39 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q222) (Tropic.Step.cmp_z _ _ _ _ q107) (@Tropic.Mag.twoMark q6 q160))) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q229) :)
   have q232 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q233 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q234 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q232 q233
   have q235 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q8) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q8) q234
   have q236 := Tropic.X.D.lack q6 q7 true q39 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q235 q231
   have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q238 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q232 q237 q185
   have q240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q241 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q242 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q232 q241
   have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q247 := fun (q221 : ¬Tropic.Promo q6 true q7 q8) => have q239 := (Tropic.X.D.lack q6 q7 true q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q8) q221 :); have q243 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q239 q240) (Tropic.X.D.negate _ _ _ _ _ q236 q238) q242 :);
     have q245 := (Tropic.X.D.doneNeg _ _ _ _ _ q243 (Tropic.X.NF.atom q6 q7) q244 :); (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q47 q7) (@And.left _ _ (@Q_large _)) q245 :)
   have q248 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q247)
   have q249 := Tropic.Step.cmp_link _ q45 _ _ q248 (Tropic.Step.cmp_z _ _ _ _ q107)
   have q250 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 21 q8 27 rfl rfl
   have q251 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 20 (Tropic.Step.cost q6 q8) 27 rfl rfl
   let q252 := Tropic.Mag.join q6 q159 q8
   have q253 := Tropic.Mag.weak _ _ _ q45 _ _ q250 _ _ q251 (Tropic.Step.cost_lb q6 q8) q249 (Tropic.Mag.twoMark q6 q252)
   have q254 := Tropic.Mag.plus _ _ _ _ q253 _ (@Tropic.Mag.weak q6 _ q252 q45 q7 _ q108 q8 _ q250 q248 (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q6 q252))
   have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q108 q107 q23 _ (Tropic.Mag.plus _ _ _ _ q220 _ q254) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true))
   have q257 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q252)
   have q258 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) _ _ q40 (@And.left _ _ (@QS_cmp _)) q130 (Tropic.Mag.leftMark _ _ _ _ q257)
   have q268 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 19 q30 27 rfl rfl
   have q269 := Tropic.spot_intro q6 ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17)
                                          (Tropic.fork q6 4 (fun h => q10) fun h => q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10
                                          (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h => q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30)
     (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35) fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) 22 q35 27 rfl rfl
   have q274 := Tropic.Step.square q6 q30 q35 (Tropic.Op.powTwo q6 q30)
   have q277 := fun (q275 : ¬Tropic.Good q6 true false q27) => @Iff.mp (0 < q27) (¬Tropic.Good q6 true true q27) (Tropic.Op.ltNot q6 q47 q27) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q275)
   have q278 := Tropic.Step.prod_sign q6 q35 q27 q38 (@Eq.refl (Hy ℝ) q38) false false q274 (Classical.byContradiction q277)
   have q279 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q280 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q30 _ _ _ 1 1 q279
   have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
   have q282 := Tropic.X.NF.mul _ q30 q30 q35 _ _ _ (Tropic.Op.powTwo q6 q30) (Tropic.X.NF.atom q6 q30) (Tropic.X.NF.atom q6 q30) q281
   let q283 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   let q284 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q285 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q286 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q30 _ _ _ 2 q285
   have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q286 rfl
   have q288 := Tropic.X.NF.mul q6 q36 q35 q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q283 q284 (@Eq.refl
     (Hy ℝ) q37) (Tropic.X.NF.atom q6 q36) q282 q287
   have q290 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q291 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q292 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q30 _ _ _ 2 q291
   have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q292 rfl
   have q294 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q295 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q30 _ _ _ 2 q294
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 rfl
   have q297 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q284
   have q298 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q293 q296 q297
   have q299 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 q35 (Tropic.Op.sub q6 q36 q27))
   have q300 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q301 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q302 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q300 q301
   have q303 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q36 q27) (Tropic.X.NF.atom q6 q36) (Tropic.X.NF.atom q6 q27) q302
   have q304 := Tropic.X.NF.mul _ q35 _ (Tropic.Op.mul q6 q35 (Tropic.Op.sub q6 q36 q27)) _ _ _ q299 q282 q303 q298
   have q305 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q6 q35 _ _ q299 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q36 q27) (@QN_cast _)))
   have q306 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q307 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q308 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q306 q307
   have q310 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
   have q311 := Tropic.X.NF.mul q6 q35 q27 q38 q283 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))) (@Eq.refl (Hy ℝ) q38) q282 (Tropic.X.NF.atom q6 q27) q310
   have q312 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 2) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q318 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q252 _ q41) _ (@Tropic.Mag.plus q6 _ q252 _ q258 _ (@Tropic.Mag.weak q6 _ q252 q45 q33 _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) q17 _
     (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q70) q61 (Tropic.Mag.twoMark q6 q252)))
   have q319 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) _ q318 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true))
   let q328 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q330 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q328
   have q331 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q332 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q331 q330
   have q333 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q30 q31) (Tropic.X.NF.atom q6 q30) (Tropic.X.NF.atom q6 q31) q332
   have q335 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q336 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q335 q331 q185
   have q337 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q338 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q335 q337
   have q352 := fun (q1 : ¬Much (aim G) q3 1) => have q16 := (fun (q15 : ¬Grow (aim G) 1 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q20 := (@Iff.mp _ (Tropic.Cmp q6 q18 q9 q19) (@RTrop.grow G (aim G) 1 q3)
     (Classical.byContradiction q16) :); have q25 := (fun (q14 : Tropic.Good q6 false false q10) => Tropic.Step.cmp_link _ _ _ _ q20 q23 (@Tropic.Step.prod_right q6 _ q10 q19 rfl q14) :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _
     (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofMul q6 _ q29 _ (@Tropic.spot_intro q6 _ 5 q29 27 rfl rfl) q10 _ (@Tropic.spot_intro q6 _ 4 q10 27 rfl rfl) q19 _ (@Tropic.spot_intro q6 _ 6 q19 27 rfl rfl) rfl
     (@Tropic.Step.cmp_link q6 q18 q9 q19 q20 q23))) :); have q76 := (Tropic.Mag.ofMul _ _ _ _ q73 _ _ q74 _ _ q75 (@Eq.refl (Hy ℝ) q19) (Tropic.Step.cmp_link _ _ _ _ q20 q23) :); have q77 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q8
     (Scale.v G)) _ q76 :); have q83 := (fun (q81 : Tropic.Good q6 false false q29) => Tropic.Step.cmp_link _ _ _ _ q20 q23 (Tropic.Step.prod_left q6 q29 q10 q19 rfl q81) :); have q85 := (Tropic.Mag.weak q6
     ({ base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q28) (Tropic.fork q6 1 (fun h => q9) fun h => q18)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4 (fun h => q10) fun h =>
          q29))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q27) fun h => Tropic.Step.cost q6 q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 11
          (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))) (Tropic.fork q6 18 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Q 510000000) (Tropic.fork q6 14 (fun h => q32) fun h => q31)) (Tropic.fork q6 16 (fun h =>
     q33) (Tropic.fork q6 17 (fun h => q26) fun h => q34))) (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => q30) (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q8) fun h => q8)) (Tropic.fork q6 23 (Tropic.fork q6 22 (fun h => q35)
     fun h => q37) (Tropic.fork q6 24 (fun h => q38) fun h => q39)))) }) (Tropic.Mag.join q6 q8 (Scale.v G)) (Scale.v G) q29 (Tropic.Pack.spot (Nat.pow 27 5)) q73 q9 (Tropic.Pack.spot (Nat.pow 27 1)) q40 q80 q83
     (Tropic.Mag.rightMark _ _ _ _ q84) :); have q154 := (fun (q44 : Tropic.Cmp q6 q45 q28 q9) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q28 27 rfl rfl) _ _ q40 q44 q52 (Tropic.Mag.rootMark q6 q45) :);
     have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q45 _ q41) _ q53 :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q28 27 rfl rfl) _ q54 (@Tropic.checked q6 _ _ 27 rfl rfl) :);
     have q78 := (Tropic.Mag.forceMark _ _ _ _ _ q56 _ (@Tropic.Mag.plus q6 _ _ _ q72 _ (@Tropic.Mag.weak q6 _ _ q45 q28 _ q56 q9 _ q40 q44 q52 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 _ _ 27 rfl rfl) :);
     have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q75 q20 q23 q78 :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q77) _ (Tropic.Mag.plus _ _ _ _ q79 _ q85) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 4 q10 27 rfl rfl) _ _ q40 q13 q25 _ q86 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q89 := (Tropic.Mag.forceMark _ _ _ _ _ q56 _ (@Tropic.Mag.plus q6 _ _ _ q42 _
     (@Tropic.Mag.weak q6 _ _ q45 q28 _ q56 q9 _ q40 q44 q52 (@Tropic.Mag.twoMark q6 _))) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q75 q20 q23 q89 :);
     have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q6 _ _ _ q29 _ q73 q9 _ q40 q80 q83 (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.rootMark q6 _))) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _ q40 q13 q25 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q91) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q115 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q105) q114 :); have q124 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q115 q117) q123 :); have q127 := (fun (q88 : ¬Tropic.Cmp q6 (Scale.v G) q17 q9) => have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q88 q23 _
     (@Tropic.Mag.weak q6 _ _ q26 q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q9 _ q40 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q6 q45 q33 q17 (Tropic.Step.cost_ub _ _ q70) q61) (@Tropic.Mag.rightMark q6 _ q8 q26
     (@Tropic.Mag.leftMark q6 _ _ q27 (Tropic.Mag.leftMark _ _ _ _ q94)))) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q125) :) :); have q128 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G q17) (Classical.byContradiction q127) :); have q129 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q34) (@Iff.refl _) q128 :); have q134 := (fun (q71 : Tropic.Cmp q6 q45 q17 q34) =>
     have q131 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ _ _ q72 _ (@Tropic.Mag.scaleLB q6 _ _ q17 _ (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl))) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q45 q33 _
     (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q70) q61 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q45 q17 _
     (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q34 _ (@Tropic.spot_intro q6 _ 18 q34 27 rfl rfl) q71 q130 (@Tropic.Mag.twoMark q6 _))) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 18 q34 27 rfl rfl) _ _ q40 q129 (Tropic.Step.cmp_link _ _ _ _ q71 q130) _ q131 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q132) :) :);
     have q140 := (Tropic.X.D.small q6 false q17 false q34 q135 q139 q134 :); have q146 := (fun (q57 : ¬Tropic.Cmp q6 q45 q17 q18) => have q141 := (Tropic.X.D.small q6 false q17 false q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q18) q57 :); have q144 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q141 q140 q143) (Tropic.X.NF.atom q6 q17) :); (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q70) q61 q144 :) :); have q147 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q146) q130 :); have q148 := (Tropic.Mag.weak _ _ _ q45 _ _ (@Tropic.spot_intro q6 _ 2 q18 27 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q6 q18) q147 (Tropic.Mag.rootMark q6 q45) :);
     have q149 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q56 q55) _ q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.plus q6 _ q45 _ (@Tropic.Mag.weak q6 _ q45 q45 q33 _
     (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) (Tropic.Step.cost_ub _ _ q70) q61 (Tropic.Mag.rootMark q6 q45)) _ (@Tropic.Mag.weak q6 _ q45 q45 q17 _
     (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q18 _ (@Tropic.spot_intro q6 _ 2 q18 27 rfl rfl) (Classical.byContradiction q146) q130 (Tropic.Mag.rootMark q6 q45))) :); have q151 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q6 _ 16 q33 27 rfl rfl) _ q150 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 17 q26 27 rfl rfl) _ _ q40 (@And.right _ _
     (@QS_cmp _)) q49 q151 :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q66 q67 q23 _ q152 q68 :); (Tropic.Mag.finish _ _ q153 :) :); have q156 := (Tropic.Mag.weak _ _ _ q45 _ _ q56 _ _ q155
     (Tropic.Step.cost_ub _ _ q154) q52 q100 :); have q179 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q154) q52 :); have q183 := (fun (q158 : Tropic.Cmp q6 q45 q18 q34) => have q180 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 _ q160 _ (@Tropic.Mag.ofUnit q6 _ q160 _ q41) _ (@Tropic.Mag.scaleLB q6 _ q160 q18 _ q56)) _ (@Tropic.Mag.plus q6 _ q160 _ (@Tropic.Mag.weak q6 _ q160 q45 q28 _ q56 q18 _ q155 (Tropic.Step.cost_ub _ _ q154) q52
     (@Tropic.Mag.twoMark q6 q160)) _ (@Tropic.Mag.weak q6 _ q160 q45 q18 _ q155 q34 _ (@Tropic.spot_intro q6 _ 18 q34 27 rfl rfl) q158 q179 (@Tropic.Mag.twoMark q6 q160))) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 18 q34 27 rfl rfl) _ _ q40 q178 (Tropic.Step.cmp_link _ _ _ _ q158 q179) _ q180 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q181) :) :);
     have q187 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q139 q183) q186 :); have q193 := (fun (q157 : ¬Tropic.Cmp q6 q45 q18 q17) => have q188 := (Tropic.X.D.small q6 false q18 false q17 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q17) q157 :); have q191 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q188 q187 q190) (Tropic.X.NF.atom q6 q18) :); (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q154) q52 q191 :) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ q155 _ _
     (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) (Classical.byContradiction q193) q179 q100 :); have q195 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ q26 q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) q9 _ q40 (@And.left _ _
     (@QS_cmp _)) q130 (@Tropic.Mag.rightMark q6 _ q8 q26 (@Tropic.Mag.leftMark q6 _ _ q27 (Tropic.Mag.leftMark _ _ _ _ q94)))) _ q194 :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q156) _ q195 :);
     have q197 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q28 27 rfl rfl) _ q196 (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _
     (@Tropic.spot_intro q6 _ 6 q19 27 rfl rfl) q20 q23 q197 :); have q199 := (Tropic.Mag.plus _ _ _ _ q198 _ (@Tropic.Mag.weak q6 _ _ _ q29 _ q73 q9 _ q40 q80 q83 (@Tropic.Mag.rightMark q6 _ _ _ q93)) :);
     have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _ q40 q13 q25 _ (Tropic.Mag.plus _ _ _ _ q43 _ q199) q200 :); have q202 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q105) q114 :);
     have q203 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q202 q117) q123 :); have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q252 _ (@Tropic.Mag.ofMul q6 _ q31 _
     (@Tropic.spot_intro q6 _ 15 q31 27 rfl rfl) q31 _ (@Tropic.spot_intro q6 _ 15 q31 27 rfl rfl) q29 _ q73 (Tropic.Op.powTwo q6 q31) q83)) _ (@Tropic.Mag.ofUnit q6 _ q252 _ q76) :); have q259 := (Tropic.Mag.plus _ _ _ _ q258 _
     (@Tropic.Mag.weak q6 _ q252 q45 q18 _ q155 q17 _ (@Tropic.spot_intro q6 _ 3 q17 27 rfl rfl) (Classical.byContradiction q193) q179 (Tropic.Mag.twoMark q6 q252)) :); have q260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q252 _
     (@Tropic.Mag.ofUnit q6 _ q252 _ q41) _ (@Tropic.Mag.weak q6 _ q252 q45 q28 _ q56 q18 _ q155 (Tropic.Step.cost_ub _ _ q154) q52 (Tropic.Mag.twoMark q6 q252))) _ q259 :); have q261 := (Tropic.Mag.forceMark _ _ _ _ _ q56 _ q260
     (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q75 q20 q23 q261 :); have q266 := (fun (q263 : Tropic.Good q6 false false q31) =>
     have q264 := (Tropic.Step.prod_left q6 q31 q31 q29 (Tropic.Op.powTwo q6 q31) q263 :); (Tropic.Step.cmp_link _ _ _ _ q20 q23 (Tropic.Step.prod_left q6 q29 q10 q19 rfl q264) :) :); have q327 := (fun (q215 : Tropic.Cmp q6 q45 q31 q30) =>
     have q267 := (Tropic.Step.prod_nz q6 q30 q30 q35 (Tropic.Op.powTwo q6 q30) (Tropic.Step.cmp_link _ _ _ _ q215 q266) (Tropic.Step.cmp_link _ _ _ _ q215 q266) :); have q270 := (Tropic.Mag.ofMul _ _ _ _ q268 _ _ q268 _ _ q269
     (Tropic.Op.powTwo q6 q30) q267 :); have q271 := (Tropic.Mag.ofUnit _ _ q252 _ (Tropic.Mag.negUnit _ _ _ q270) :); have q272 := (Tropic.Mag.plus _ _ _ _ q256 _ (Tropic.Mag.plus _ _ _ _ q262 _ q271) :); have q315 := (fun
     (q273 : ¬Tropic.Cmp q6 q45 q38 q37) => have q289 := (Tropic.X.D.small q6 true q38 true q37 q284 q288 q273 :); have q309 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q289 q290)
     (Tropic.X.D.good _ _ q38 _ _ _ q304 q305) q308 :); have q313 := (Tropic.Step.sign_zero _ _ q278 (Tropic.X.D.doneNeg _ _ _ _ _ q309 q311 q312) :); (Tropic.Step.prod_nz _ q35 q27 _ (@Eq.refl (Hy ℝ) q38) q267
     (Tropic.Step.cmp_z _ _ _ _ q98) q313 :) :); have q316 := (Tropic.Step.prod_nz q6 q35 q27 q38 rfl q267 (Tropic.Step.cmp_z _ _ _ _ q98) :); have q317 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q315) q316 :);
     have q320 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 23 q37 27 rfl rfl) _ _ q40 (@And.left _ _ (@And.right _ _ (@launch_gain f))) q317 q319 :); have q321 := (Tropic.Mag.plus _ _ _ _ q320 _
     (@Tropic.Mag.strong q6 _ q252 q26 q9 _ q40 q27 _ q99 q98 q23) :); have q322 := (Tropic.Mag.ofUnit _ _ q252 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofMul q6 _ q35 _ q269 q27 _ q99 q38 _ (@Tropic.spot_intro q6 _ 24 q38 27 (@Eq.refl
     (Hy ℝ) q38) rfl) (@Eq.refl (Hy ℝ) q38) q316)) :); have q323 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q252 _ (@Tropic.Mag.weak q6 _ q252 q45 q31 _ (@Tropic.spot_intro q6 _ 15 q31 27 rfl rfl) q30 _ q268 q215 q266
     (Tropic.Mag.twoMark q6 q252)) 2) _ (@Tropic.Mag.weak q6 _ q252 q45 q38 _ (@Tropic.spot_intro q6 _ 24 q38 27 (@Eq.refl (Hy ℝ) q38) rfl) q37 _ (@Tropic.spot_intro q6 _ 23 q37 27 (@Eq.refl (Hy ℝ) q37) rfl)
     (Classical.byContradiction q315) q316 (Tropic.Mag.twoMark q6 q252)) :); have q324 := (Tropic.Mag.plus _ _ _ _ q321 _ (Tropic.Mag.plus _ _ _ _ q322 _ q323) :); have q325 := (Tropic.Mag.forceOut _ _ _ _ _ _ q74 _ _ q40 q13 q25 _
     (Tropic.Mag.plus _ _ _ _ q272 _ q324) (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); have q326 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q219 q255) q325 :); (Tropic.Mag.finish _ _ q326 :) :);
     have q329 := (Tropic.X.D.small q6 false q31 false q30 q328 (Tropic.X.NF.atom q6 q30) q327 :); have q343 := (fun (q214 : ¬Tropic.Cmp q6 q45 q31 q32) => have q334 := (Tropic.X.D.small q6 false q31 true q32 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q328 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q333 q214 :);
     have q339 := (Tropic.X.D.plus _ _ _ _ _ _ q329 (Tropic.X.D.negate _ _ _ _ _ q334 q336) q338 :); have q340 := (Tropic.X.D.donePos _ _ _ _ q339 (Tropic.X.NF.atom q6 q31) :); have q341 := (Tropic.Step.prod_left q6 q31 q31 q29
     (Tropic.Op.powTwo q6 q31) q340 :); (Tropic.Step.cmp_link _ _ _ _ q20 q23 (Tropic.Step.prod_left q6 q29 q10 q19 rfl q341) :) :); have q344 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q343) q266 :);
     have q345 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q26) q27) q7) (Q 509000000)) (Scale.v G)) _ (@Tropic.Mag.ofMul q6 _ q31 _
     (@Tropic.spot_intro q6 _ 15 q31 27 rfl rfl) q31 _ (@Tropic.spot_intro q6 _ 15 q31 27 rfl rfl) q29 _ q73 (Tropic.Op.powTwo q6 q31) q83) :); have q346 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
     (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q26) q27) q7) (Q 509000000)) (Scale.v G)) _ q76 :); have q347 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ _ _ q42 2) _ (Tropic.Mag.plus _ _ _ _ q345 _ q346) :);
     have q348 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ _ _ q32 _ (@Tropic.spot_intro q6 _ 14 q32 27 rfl rfl) q9 _ q40 q213 q344) _ (@Tropic.Mag.times q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q45 q31 _
     (@Tropic.spot_intro q6 _ 15 q31 27 rfl rfl) q32 _ (@Tropic.spot_intro q6 _ 14 q32 27 rfl rfl) (Classical.byContradiction q343) q266 q100) 2) :); have q349 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ _ _ q198 _
     (@Tropic.Mag.strong q6 _ _ q8 q10 _ q74 q9 _ q40 q13 q25)) _ q348 :); have q350 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q32 27 rfl rfl) _ _ q40 q213 q344 _ (Tropic.Mag.plus _ _ _ _ q347 _ q349)
     (@Tropic.checked q6 _ _ 27 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q350) :)
   exact Classical.byContradiction q352)

variable {d : Deck (room Ω pos)} {f : Fuel}

theorem Late.keeps (l : d.Late f) (e : Seats I) (g : HPerm Ω) (s b)
    (h : (d.base (shelf e s) b).pull g ≈ᵣ[peak G] d.base (shelf e s) b) :
    (d.field e f (indicator s (sign b))).pull g ≈ᵣ[aim G]
      d.field e f (indicator s (sign b)) := by
  have eq := l.indicator_field e s b
  refine (eq.pull g).trans (Ray.Near.trans ?_ eq.symm)
  rw [Y,Gain.pull,Gain.pull]
  exact ((launch f).near (cool.near h)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _ _ _
                                                  let q2 := Scale.v accuracy
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Step.one q5
                                                  let q8 := Q 503000000
                                                  have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                    (Tropic.Step.of_zero q5 q8 true q7)
                                                  have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                  let q13 := Scale.v polish
                                                  let q14 := Scale.R.val (Scale.res G q13)
                                                  let q15 := Scale.R.val (Scale.res G q2)
                                                  let q17 := q2 - q15
                                                  let q18 := Tropic.Step.cost q5 q13
                                                  let q19 := q13 - q14
                                                  have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q21 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q17) (Tropic.fork q5 1 (fun h => q6) fun h => q15)) (Tropic.fork q5 3
                                                                                     (fun h => q2) (Tropic.fork q5 4 (fun h => q18) fun h => Tropic.Step.cost q5 q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q14) (Tropic.fork q5 7
                                                    (fun h => q13) fun h => Q 509000000)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q19) fun h => Q 510000000) (Tropic.fork q5 11 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
                                                  let q24 := Tropic.Step.two q5
                                                  have q25 := Tropic.spot_intro q5 q21 8 (Q 509000000) 11 rfl rfl
                                                  have q26 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                                                  have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q26)
                                                  have q32 := Tropic.spot_intro q5 q21 10 (Q 510000000) 11 rfl rfl
                                                  have q33 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                  have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q33)
                                                  have q35 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                                  have q36 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rightMark _ _ _ _ q35)
                                                  have q37 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) 11 rfl rfl
                                                  have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q32 q34 q11 _ q36 q37
                                                  have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl)
                                                  have q41 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                  have q44 := fun (q42 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                                  have q49 := fun (q39 : Tropic.Cmp q5 q24 q18 q6) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q39 q44 (Tropic.Mag.twoMark q5 q8) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _
                                                    (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q5 q21 _ 11 rfl rfl) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.right _ _
                                                    (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q25 q27 q11 _ q47
                                                    (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :)
                                                  have q50 := Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q49) q44
                                                  have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q50
                                                    (@Tropic.Mag.leftMark q5 _ _ _ q35)
                                                  have q54 := fun (q31 : ¬Tropic.Cmp q5 (Scale.v G) q13 q6) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q31 q11 _ q51 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q52) :)
                                                  have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx G q13) (Classical.byContradiction q54)
                                                  have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q19) (@Iff.refl _) q55
                                                  have q57 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q40)
                                                  have q58 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl)
                                                  have q61 := fun (q30 : Tropic.Cmp q5 q24 q13 q19) => have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) _ (@Tropic.Mag.plus q5 q21 _ _
                                                    (@Tropic.Mag.weak q5 q21 _ q24 q18 _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44
                                                    (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q21 _ q24 q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q30 q50
                                                    (@Tropic.Mag.twoMark q5 _))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q56
                                                    (Tropic.Step.cmp_link _ _ _ _ q30 q50) _ q59 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
                                                  have q62 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q61
                                                  have q66 := fun (q28 : ¬Tropic.Cmp q5 q24 q13 q14) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) q28 :);
                                                    have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q62 :);
                                                    have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q13 _ (@Tropic.Lin.radd q5 q21 q19 _ (@Tropic.spot_intro q5 q21 9 q19 11 rfl rfl) q14 _
                                                    (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (@Tropic.Op.subRow q5 q13 q14))) _ q63 :);
                                                    (Tropic.Lin.finish q5 q21 false q13 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) q64 0 (@Tropic.checked q5 q21 _ 11 rfl rfl) q50 :)
                                                  have q67 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q50
                                                  have q68 := Tropic.spot_intro q5 q21 5 (Tropic.Step.cost q5 q14) 11 rfl rfl
                                                  have q69 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 q14)
                                                  have q70 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q5 q14) q67 q69
                                                  have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q14 _ (@Tropic.spot_intro q5 q21 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 q14 (@Tropic.Mag.rootMark q5 _))) _ q70
                                                  have q72 := Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q24 q18 _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) q13 _
                                                    (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44 q69) _ (@Tropic.Mag.weak q5 q21 _ q24 q13 _ (Tropic.spot_intro q5 q21 7 q13 11 rfl rfl) q14 _
                                                    (Tropic.spot_intro q5 q21 6 q14 11 rfl rfl) (Classical.byContradiction q66) q50 q69))
                                                  have q73 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 4 q18 11 rfl rfl) _ q72 (@Tropic.checked q5 q21 _ 11 rfl rfl)
                                                  have q74 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q27) q73
                                                  have q75 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                                                  have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ q25 q27 q11 _ q74 q75
                                                  have q82 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 11 _ 11 rfl rfl) q6 _
                                                    (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 _ _ (@Tropic.spot_intro q5 q21 12 _ 11 rfl rfl) q2 _
                                                    (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 11 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                  have q84 := Tropic.spot_intro q5 q21 12 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                                  have q85 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 503000000))
                                                  have q88 := fun (q81 : ¬Tropic.Promo q5 true q6 q2) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q81 :); have q86 := (Tropic.Lin.plus _ _ _ _
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q84 q85) :);
                                                    (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 11 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12))
                                                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 1 (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                  have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                                  have q96 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q17 _ (@Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) q15 _
                                                    (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q15)))
                                                  have q105 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                  have q107 := fun (q1 : ¬Grow (peak G) (aim G) 1) => have q16 := (fun (q12 : Tropic.Cmp q5 q14 q15 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q12) :);
                                                    have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@Scale.R.mod G (Scale.res G q2))
                                                    (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q80 := (fun (q23 : Tropic.Cmp q5 q24 q15 q2) => have q77 := (Tropic.Mag.plus _ _ _ _
                                                    (@Tropic.Mag.weak q5 q21 _ q8 q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                    (@Tropic.Step.cmp_link q5 q24 q15 q2 q23 (Tropic.Step.cmp_z _ _ _ _ q16)) (@Tropic.Mag.leftMark q5 _ q8 q14 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q21 _ q24 q15 _
                                                    (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q23 (Tropic.Step.cmp_z _ _ _ _ q16) q69) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q16 q11 _ q77 (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                    (Tropic.Mag.joinOut _ _ _ _ q76 q78) :) :); have q90 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q80 (Tropic.Step.cmp_link _ q24 _ _ q89 q11) :); have q92 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                                                    have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) q3 q11 _ (Tropic.Mag.plus _ _ _ _ q22 _ q90)
                                                    (@Tropic.checked q5 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q92) :);
                                                    have q94 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q93 :); have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q21 3 q2 11 rfl rfl) q80 :);
                                                    have q101 := (fun (q95 : ¬Tropic.Cmp q5 q24 q15 q17) => have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) q95 :);
                                                    have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q97 (Tropic.Pack.spot (Nat.pow 11 0)) q98 :); (Tropic.Lin.finish q5 q21 false q15 true
                                                    (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                    (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot
                                                    (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q5 q21 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q16) :) :); have q102 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q103 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) q16 q11 :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 11 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) (Classical.byContradiction q101) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                    have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q17 11 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 11 rfl rfl) q94 q102 _
                                                    (Tropic.Mag.plus _ _ _ _ q103 _ q104) q105 :); (Tropic.Mag.finish _ _ q106 :)
                                                  exact Classical.byContradiction q107))

theorem Late.rotates (l : d.Late f) (e : Seats I) (p : HPerm I) (g : HPerm Ω)
    (x : ∀ i, d.Spot g (ipair live (bankSpin e p i)) (ipair live i)) (v : Temp I) :
    (d.field e f (spin p v)).pull g ≈ᵣ[peak G] d.field e f v := by
  refine ((l.plays.field _ _ _).pull g).trans (Ray.Near.trans ?_ (l.plays.field _ _ _).symm)
  rw [line,line,Gain.pull]
  apply Gain.near
  apply l.plays.spin _ _ _ _ _ (bankSpin e p) x
  simp [stamp_moves]

/-- Sample permutation preserves reserve singleton waves. -/
def Rest (d : Deck (room Ω pos)) (g : HPerm Ω) :=
  ∀ i, d.Spot g (ipair spare i) (ipair spare i)

/-- Along specified action on samples: bit-index covariance of active
singleton waves and menu invariance of indicated reads, plus reserve
preservation in each case. -/
structure Accent [HFinite I] (d : Deck (room Ω pos)) (e : Seats I) (menu : Menu I)
    (act : HPerm (Packet I) → HPerm Ω) : Prop where
  rotate (p : HPerm I) (i) :
    d.Spot (act (sew p)) (ipair live (bankSpin e p i)) (ipair live i)
  plus (p) (in_menu : p ∈ menu) (s) (k : Preserves p s) :
    (d.base (shelf e s) plus).pull (act p) ≈ᵣ[peak G] d.base (shelf e s) plus
  minus (p) (in_menu : p ∈ menu) (s) (k : Preserves p (oppSet s)) :
    (d.base (shelf e s) minus).pull (act p) ≈ᵣ[peak G] d.base (shelf e s) minus
  rotate_rest (p : HPerm I) : d.Rest (act (sew p))
  menu_rest (p) (in_menu : p ∈ menu) : d.Rest (act p)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
