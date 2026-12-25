-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Rig
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.EllipticRank.HX.HSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Clock

variable (c : Clock G)

abbrev Time := HFin c.N

instance : Nonempty c.Time := by
  have pos : 0 < c.N := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            have q4 := Tropic.X.Map.strict q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (N c) 0
                            let q6 : (Hy ℝ) := hnatCast (N c)
                            let q7 := Tropic.Op.sub q3 q6 (hnatCast 0)
                            have q8 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                            have q9 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                            have q10 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q8 rfl q9
                            have q11 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                              (Tropic.X.NF.setup q3))))
                            have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (hnatCast 0)) (Tropic.X.NF.atom q3 q6) q10 q11
                            have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (M c)) q6 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
                            have q19 := fun (q5 : Tropic.Good q3 true true q7) => have q14 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q12 q5) q13 :); have q16 := (Tropic.X.D.doneNeg _ _ _ _ _ q14
                              (Tropic.X.NF.atom q3 q6) q15 :); have q17 := (Tropic.Step.sign_zero q3 q6 (Cash.NSARules.nat_nonneg (N c)) q16 :); (Tropic.Step.cmp_z _ _ _ _ q18 q17 :)
                            have q21 := fun (q1 : ¬0 < N c) => q1 (@Iff.mpr _ (¬Tropic.Good q3 true true q7) q4 q19)
                            exact Classical.byContradiction q21)
  unfold Time
  generalize c.N = n at pos ⊢
  (suffices q0 : ∀ (x8 : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x8) → Nonempty (Fin x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q14 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q13 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin n) _ q10) (fun (q11 : ShelfModel.Sample) => q0 _ (q8 q11)) :);
        (Transfer.doneBase q7.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ pos _ q6 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
      exact Transfer.doneClose _ _ q16); clear n pos; intro n pos); exact ⟨⟨0,pos⟩⟩

instance small_Time : G.Small c.Time := Scale.small_hFin c.N_mod

end Clock

namespace Std

def jump (n : ℕ) (a : ℤ) (z : Fin n) : Fin n :=
  ⟨((z.val+a) % n).toNat, by
    have hz := z.isLt
    have := Int.emod_lt_of_pos (z.val+a) (show 0 < (n : ℤ) by omega)
    omega⟩

theorem jump_val (n : ℕ) (a : ℤ) (z : Fin n) :
    ((jump n a z).val : ℤ) = (z.val+a)%n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := z.isLt; omega))

theorem jump_inv (n : ℕ) (a : ℤ) (z : Fin n) :
    jump n (-a) (jump n a z) = z := by
  ext; apply Int.ofNat_inj.mp
  rw [jump_val,jump_val,Int.emod_add_emod]
  simp
  exact Int.emod_eq_of_lt (by omega) (by omega)

def jumpPerm (n : ℕ) (a : ℤ) : Fin n ≃ Fin n :=
  ⟨jump n a, jump n (-a), jump_inv n a, fun z => by simpa using jump_inv n (-a) z⟩

theorem hit (b : ℕ) (a : ℤ) (h : ¬(2:ℤ)^b ∣ a) :
    ∃ s k : ℤ, 2*s*a = 2^b * (1+2*k) := by
  induction b with
  | zero => simp at h
  | succ b ih =>
    by_cases g : (2:ℤ)^b ∣ a
    · obtain ⟨k,rfl⟩ := g
      have : k % 2 = 1 := by
        by_contra hh
        have : k = 2*(k/2) := by omega
        exact h ⟨k/2, by rw [pow_succ,mul_assoc,←this]⟩
      refine ⟨1,k/2, ?_⟩
      rw [show 1+2*(k/2) = k by omega, pow_succ]; ring
    · obtain ⟨s,k,e⟩ := ih g
      refine ⟨2*s,k,?_⟩
      rw [pow_succ',mul_assoc, e]; ring

theorem hit' (b : ℕ) (a : ℤ) (lt : |a| < (2^b : ℕ)) (h : a ≠ 0) :
    ∃ s k : ℤ, s*a = ((2^b/2 : ℕ):ℤ) + ((2^b : ℕ):ℤ)*k := by
  have g : ¬(2:ℤ)^b ∣ a := by
    intro ha; push_cast at lt
    exact lt.not_ge (Int.le_of_dvd (abs_pos.mpr h) (by rcases abs_choice a with e|e <;> simpa [e]))
  cases b with
  | zero => simp at g
  | succ b =>
    obtain ⟨s,k,e⟩ := hit _ _ g
    refine ⟨s,k,?_⟩
    rw [pow_succ,Nat.mul_div_left _ (by decide)]
    rw [pow_succ] at e
    push_cast; linarith only [e]

end Std

def jump (n : ℕˢ) (a : ℤˢ) : HPerm (HFin n) :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin (delta% (delta% ρ.1).2) ≃ Fin (delta% (delta% ρ.1).2)) (fun ρ => Std.jumpPerm (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ)
    (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) a) (HPerm (HFin n)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q13 := (fun
         (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 a q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q4 q6 q5 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ =>
         Fin ρ.1.2 ≃ Fin ρ.1.2) (fun ρ => Std.jumpPerm ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) a) (HPerm (HFin n)) (fun i =>
         ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
       exact Transfer.doneClose _ _ q17))

def zval {n : ℕˢ} (z : HFin n) : ℤˢ := hval z

set_option maxHeartbeats 4000000 in
theorem zval_jump {n : ℕˢ} (z : HFin n) (a : ℤˢ) :
    ∃ k : ℤˢ, zval (jump n a z) = zval z + a + n*k := by
  (suffices q0 : ∀ {n : ℕ} (a : ℤ) (z : Fin n), ∃ k, Nat.cast (DFunLike.coe (Std.jumpPerm n a) z).val = Nat.cast z.val + a + Nat.cast n * k from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := HEquiv.eval (jump n a) z
      have q17 := @HEquiv.eval._proof_1 (HFin n) (HFin n) (jump n a) z
      have q34 := fun (q18 : ShelfModel.Stage) => have q32 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q18 n q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q19 (@Transfer.Prog.models_empty q18) q20 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q19 i))
        (@Transfer.Prog.models_empty q18) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q19 i)) q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q27 :); have q30 := (fun (q21 : ShelfModel.Sample → ℤ) (q22 : Rep q18 a q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q21 q23 q22 :); have q29 := (@Transfer.Prog.fits q18
        ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin ρ.1.2 ≃ Fin ρ.1.2) (fun ρ => Std.jumpPerm ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty n) a) (HPerm (HFin n)) (fun i => ⟨⟨PUnit.unit, q19 i⟩, q21 i⟩) q24 q28 :); (Transfer.doneBase q18 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℤ) q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q32 :)
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q64 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 a q4) => have q63 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i)))
        (q10 : Rep q8.stage z q9) => have q58 := (fun (q11 : NSA.Obj.El (fixed ℤ)) (q12 : Reidx q8.stage) (q13 : ShelfModel.Sample → ℤ) (q14 : Rep q12.stage q11 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _
        (@Transfer.Prog.models_push _ _ _ _ _ a _ _ q16 (@Rep.reidx _ _ _ a _ (@Rep.reidx q1 _ _ a q4 q5 q8) q12)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q8.run
        (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q8.run
        (q12.run i)))) q36 (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q38 := (@Transfer.Prog.models_push q12.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (HFin n) (HFin n)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HFin n)) (jump n a) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q8.run
        (q12.run i)))⟩, Fin (q2 (q8.run (q12.run i)))⟩) (fun i => Std.jumpPerm (q2 (q8.run (q12.run i))) (q4 (q8.run (q12.run i)))) q37 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ z _ (fun i => q9
        (q12.run i)) q38 (Rep.reidx q10 q12) :); have q40 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q15 (fun i =>
        ⟨PUnit.unit, q2 (q8.run (q12.run i))⟩) (fun i => DFunLike.coe (Std.jumpPerm (q2 (q8.run (q12.run i))) (q4 (q8.run (q12.run i)))) (q9 (q12.run i))) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q39) :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n q15) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q15) _ (fun i => (DFunLike.coe (Std.jumpPerm (q2 (q8.run (q12.run i))) (q4
        (q8.run (q12.run i)))) (q9 (q12.run i))).val) (@Transfer.Prog.models_empty q12.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval q15)) _ q42 :);
        have q44 := (@instAddHy._proof_1 ℤ Int.instAdd (zval z + a) (hnatCast n * q11) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ _ q16 (Rep.reidx q10 q12)) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q9 (q12.run i)).val) (@Transfer.Prog.models_empty q12.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q9 (q12.run i)).val) (@Transfer.Prog.models_empty q12.stage) q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q4 (q8.run (q12.run i))) q48 (Rep.reidx (Rep.reidx q5 q8) q12) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd
        (zval z) a) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z + a) _ (fun i => Nat.cast (q9 (q12.run i)).val + q4 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q50 :);
        have q52 := (@instMulHy._proof_1 ℤ Int.instMul (hnatCast n) q11 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt n) _ q16 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
        (hnatCast n) _ (fun i => Nat.cast (q2 (q8.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q11 _ q13 q54 q14 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast n * q11) _ (fun i => Nat.cast (q2 (q8.run (q12.run i))) * q13 i) q51 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q55) :); (Transfer.tr_eq _ _
        (zval q15) _ _ _ q43 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q56) :) :); have q59 := (@Transfer.tr_ex q8.stage (fixed ℤ) (fun i => ℤ) (fun k => zval q15 = zval z + a + hnatCast n * k) (fun i k => Nat.cast (DFunLike.coe (Std.jumpPerm
        (q2 (q8.run i)) (q4 (q8.run i))) (q9 i)).val = Nat.cast (q9 i).val + q4 (q8.run i) + Nat.cast (q2 (q8.run i)) * k) (@Transfer.tr_std q8.stage Type ℤ) q58 :); have q61 := (fun (q60 : ShelfModel.Sample) => @q0 (q2 (q8.run q60)) (q4
        (q8.run q60)) (q9 q60) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q59 q61) :) :); (Transfer.discharge _ _ (HFin n) _ _ q7 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
      exact Transfer.doneClose _ _ q68); clear n z a; intro n a z)
  refine ⟨-((z.val+a)/n),?_⟩
  change ((Std.jump n a z).val : ℤ) = _
  rw [Std.jump_val,mul_neg]
  linarith only [Int.emod_add_mul_ediv (z.val+a) (n:ℤ)]

variable {c : Clock G} {X : C.Obj}
namespace Beat
variable (u : Beat c X)

theorem add_period (a k : ℤˢ) : u.w (a+c.N*k) = u.w a := by
  rw [u.add, u.period]; ext; simp

theorem add_half (a : ℤˢ) : u.w (a+((c.N/2 : ℕˢ):ℤˢ)) = -u.w a := by
  rw [u.add, u.half]; ext; simp

include u
theorem eq_zero_of_neg (f : X ⟶ₕ X) (h : f = -f) : f = 0 := by
  have hh : f + f = 0 := (congrArg (f + ·) h).trans (add_neg_cancel f)
  ext x
  have : f x ∈ₕ (Hom.id X + Hom.id X).ker := by
    simpa using HX.Hom.congr hh x
  rw [u.two_ker] at this; simpa using this

theorem orthogonal (a : ℤˢ) (h : -(c.N:ℤˢ) < a) (h' : a < c.N) (ne : a ≠ 0) :
    (∑ₕ z : c.Time, u.w (zval z * a)) = 0 := by
  have hit (b : ℕˢ) (l : -((2^b : ℕˢ):ℤˢ) < a) (r : a < ((2^b : ℕˢ):ℤˢ)) :
      ∃ s k : ℤˢ, s*a = ((2^b/2 : ℕˢ):ℤˢ) + ((2^b : ℕˢ):ℤˢ)*k := by
    (suffices q0 : ∀ (x14 : ℤ), (@Not (@Eq ℤ x14 (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0))) → ∀ (b : ℕ), -Nat.cast (Nat.cast (nat_lit 2) ^ b) < x14 → x14 < Nat.cast (Nat.cast (nat_lit 2) ^ b) → ∃ (s : ℤ) (k : ℤ), s * x14 = Nat.cast
       (Nat.cast (nat_lit 2) ^ b / Nat.cast (nat_lit 2)) + Nat.cast (Nat.cast (nat_lit 2) ^ b) * k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q10 : (NSA.Obj.El (fixed ℕ)) := 2 ^ b
        let q11 : (Hy ℤ) := hnatCast q10
        let q41 := q10 / 2
        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℤ 0) :); have q68 := (fun (q5 : Reidx q1)
          (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q66 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage b q7) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _
          (@Transfer.Prog.models_push _ _ _ _ _ b _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ ℕ _)) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q10 _ ((fun i => Nat.cast 2 ^ q7 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q5.stage) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q10) _ q13 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q11 _ ((fun i => Nat.cast (Nat.cast 2 ^ q7 i) : (ShelfModel.Sample → ℤ)) :) (@Transfer.Prog.models_empty q5.stage) q14 :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt q11) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-q11) _ (fun i => -Nat.cast (Nat.cast 2 ^ q7 i) :)
          (@Transfer.Prog.models_empty q5.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q5.run i)) q17 (Rep.reidx q3 q5) :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q18 :); have q65 := (fun (q20 : Reidx q5.stage) (q21 : (∀ (i : ShelfModel.Sample), -Nat.cast (Nat.cast 2 ^ q7 (q20.run i)) < q2 (q5.run (q20.run i)) :)) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
          (fixed ℤ) _ a _ (fun i => q2 (q5.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q5) q20) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _
          (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ b q7 q8 q20)) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ ((fun i => Nat.cast 2 ^ q7 (q20.run i) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q20.stage) q23 :);
          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q10) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q11 _ ((fun i => Nat.cast (Nat.cast 2 ^ q7
          (q20.run i)) : (ShelfModel.Sample → ℤ)) :) q22 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q64 := (fun (q28 : Reidx q20.stage) (q29 : (∀ (i : ShelfModel.Sample), q2 (q5.run (q20.run
          (q28.run i))) < Nat.cast (Nat.cast 2 ^ q7 (q20.run (q28.run i))) :)) => have q58 := (fun (q30 : NSA.Obj.El (fixed ℤ)) (q31 : Reidx q28.stage) (q32 : ShelfModel.Sample → ℤ) (q33 : Rep q31.stage q30 q32) => have q56 := (fun
          (q34 : NSA.Obj.El (fixed ℤ)) (q35 : Reidx q31.stage) (q36 : ShelfModel.Sample → ℤ) (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q30 _ (fun i => q32 (q35.run i))
          (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q33 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q5.run (q20.run (q28.run (q31.run (q35.run i)))))) q38 (@Rep.reidx _ _ _ a _
          (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (Rep.reidx (Rep.reidx q3 q5) q20) q28) q31) q35) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q30 a) _ q39 :);
          have q42 := (@instAddHy._proof_1 ℤ Int.instAdd (hnatCast q41) (q11 * q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q35.stage)
          (@Transfer.tr_std q35.stage ℕ (Nat.cast 2)) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q20) q28) q31) q35 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q7 (q20.run (q28.run
          (q31.run (q35.run i))))) q43 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ ((fun i =>
          Nat.cast 2 ^ q7 (q20.run (q28.run (q31.run (q35.run i)))) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q35.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i =>
          Nat.cast 2) q47 (@Transfer.tr_std q35.stage ℕ (Nat.cast 2)) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv q10 2) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q41 _ ((fun i => Nat.cast 2 ^ q7 (q20.run (q28.run (q31.run (q35.run i)))) / Nat.cast 2 : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q35.stage) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt q41) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q41) _ ((fun i => Nat.cast (Nat.cast 2 ^ q7 (q20.run (q28.run (q31.run
          (q35.run i)))) / Nat.cast 2) : (ShelfModel.Sample → ℤ)) :) (@Transfer.Prog.models_empty q35.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q11 q34) _
          (@Transfer.Prog.models_push _ _ _ _ _ q34 _ q36 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt q10) _ q47)) q37) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q11 * q34) _ (fun i => Nat.cast (Nat.cast 2 ^ q7 (q20.run (q28.run (q31.run
          (q35.run i))))) * q36 i :) q52 q53 :); (Transfer.tr_eq _ _ _ _ _ _ q40 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q54) :) :); (@Transfer.tr_ex q31.stage (fixed ℤ) (fun i => ℤ) (fun k => q30 * a = hnatCast q41 + q11 * k) (fun i k =>
          q32 i * q2 (q5.run (q20.run (q28.run (q31.run i)))) = Nat.cast (Nat.cast 2 ^ q7 (q20.run (q28.run (q31.run i))) / Nat.cast 2) + Nat.cast (Nat.cast 2 ^ q7 (q20.run (q28.run (q31.run i)))) * k :)
          (@Transfer.tr_std q31.stage Type ℤ) q56 :) :); have q59 := (Transfer.tr_ex _ _ (fun s => ∃ k, s * a = hnatCast q41 + q11 * k) (fun i s => ∃ k, s * q2 (q5.run (q20.run (q28.run i))) = Nat.cast (Nat.cast 2 ^ q7 (q20.run
          (q28.run i)) / Nat.cast 2) + Nat.cast (Nat.cast 2 ^ q7 (q20.run (q28.run i))) * k :) (@Transfer.tr_std q28.stage Type ℤ) q58 :); have q62 := (fun (q60 : ShelfModel.Sample) => q0 _ (q6 (q20.run (q28.run q60))) _ (q21 (q28.run q60))
          (q29 q60) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q59 q62) :) :); (Transfer.dischargeProof _ _ _ r _ q27 q64 :) :); (Transfer.dischargeProof _ _ _ l _ q19 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q5.stage Type ℕ) q66 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_not _ _ q4) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q70 :)
        exact Transfer.doneClose _ _ q72); clear a h h' ne b l r; intro a ne b l r)
    exact Std.hit' _ _ (abs_lt.mpr ⟨l,r⟩) ne
  obtain ⟨s,k,e⟩ : ∃ s k : ℤˢ, s*a = ((c.N/2 : ℕˢ):ℤˢ) + c.N*k := hit _ h h'
  apply u.eq_zero_of_neg
  rw [← Hom.sum_neg (by exact fun I => plot_fun fun J r x a_1 => Plot.app (u.legal_w J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›))))) (legal_auto a J))))]
  refine (Hom.sum_reindex (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (u.legal_w J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ)
    (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›))))) (legal_auto a J)))) (jump _ s) _).symm.trans (Hom.sum_congr fun z => ?_)
  obtain ⟨j,hj⟩ := zval_jump z s
  have : zval (jump c.N s z) * a = zval z*a + ((c.N/2 : ℕˢ):ℤˢ) + c.N*(k+j*a) := by
    (suffices q0 : ∀ (capture : ℕ) (s : ℤ) (z : Fin capture) (j : ℤ), Nat.cast (DFunLike.coe (Std.jumpPerm capture s) z).val = Nat.cast z.val + s + Nat.cast capture * j → ∀ (a k : ℤ), s * a = Nat.cast (capture / Nat.cast
       (nat_lit 2)) + Nat.cast capture * k → Nat.cast (DFunLike.coe (Std.jumpPerm capture s) z).val * a = Nat.cast z.val * a + Nat.cast (capture / Nat.cast (nat_lit 2)) + Nat.cast capture * (k + j * a) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := HFin (Clock.N c)
        let q12 := HEquiv.eval (jump (Clock.N c) s) z
        let q13 := hval q12
        have q15 := @HEquiv.eval._proof_1 q9 q9 (jump (Clock.N c) s) z
        let q23 := GermKit.U.standard Type
        let q28 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)
        have q34 := fun (q16 : ShelfModel.Stage) => have q32 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 (Clock.N c) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ q17
          (@Transfer.Prog.models_empty q16) q18 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q9 _ (fun i => Fin (q17 i))
          (@Transfer.Prog.models_empty q16) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q9 _ (fun i => Fin (q17 i)) q24 q22 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q25 :);
          have q30 := (fun (q19 : ShelfModel.Sample → ℤ) (q20 : Rep q16 s q19) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ s _ q19 q21 q20 :); have q29 := (@Transfer.Prog.fits q16 ((_ : (_ : PUnit.{1}) × ℕ) × ℤ)
          (fun ρ => Fin ρ.1.2 ≃ Fin ρ.1.2) (fun ρ => Std.jumpPerm ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) q28 s) (HPerm q9) (fun i => ⟨⟨PUnit.unit, q17 i⟩, q19 i⟩) q27 q26 :);
          (Transfer.doneBase q16 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℤ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q32 :)
        let q40 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q23 Transfer.Prog.empty q9) q9
        let q47 : (Hy ℤ) := hnatCast (Clock.N c)
        have q48 := @instAddHy._proof_1 ℤ Int.instAdd (zval z + s) (q47 * j)
        let q62 := zval q12
        have q71 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q72 := Clock.N c / 2
        let q73 : (Hy ℤ) := hnatCast q72
        let q99 := zval z * a + q73
        let q100 := k + j * a
        have q101 := @instAddHy._proof_1 ℤ Int.instAdd q99 (q47 * q100)
        have q102 := @instAddHy._proof_1 ℤ Int.instAdd (zval z * a) q73
        have q142 := fun (q1 : ShelfModel.Stage) => have q140 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q138 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 s q4) => have q136 := (fun (q6 : Reidx q1)
          (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage z q7) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
          (Rep.reidx q3 q6) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ s _ (fun i => q4 (q6.run i)) q14 (Rep.reidx q5 q6) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q35 :);
          have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q9 _ (fun i => Fin (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q37 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q9 _ (fun i => Fin (q2 (q6.run i))) q38 q37 :); have q41 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
          (HEquiv q9 q9) q40 (jump (Clock.N c) s) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q6.run i))⟩, Fin (q2 (q6.run i))⟩) (fun i => Std.jumpPerm (q2 (q6.run i)) (q4 (q6.run i))) q39 q36 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q9 _ z _ q7 q41 q8 :); have q43 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q9 q28 q12 (fun i => ⟨PUnit.unit, q2 (q6.run i)⟩) (fun i => DFunLike.coe (Std.jumpPerm (q2 (q6.run i)) (q4
          (q6.run i))) (q7 i)) q14 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q42) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) q12) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q13 _ (fun i => (DFunLike.coe (Std.jumpPerm (q2 (q6.run i)) (q4 (q6.run i))) (q7 i)).val) (@Transfer.Prog.models_empty q6.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt q13) _ q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q9 _ z _ q7 q14 q8 :); have q50 := (@Transfer.Prog.rep_read q6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ =>
          ℕ) (fun ρ => ρ.2.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q9 q28 z) (fixed ℕ) (@hval._proof_1 (Clock.N c) z) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q7 i⟩) q49 :); have q51 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ s _
          (fun i => q4 (q6.run i)) q53 (Rep.reidx q5 q6) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd (zval z) s) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
          (zval z + s) _ (fun i => Nat.cast (q7 i).val + q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (Clock.N c)) _ q14 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q47 _ (fun i => Nat.cast (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q57 :); have q134 := (fun (q10 : ShelfModel.Sample → ℤ)
          (q11 : Rep q6.stage j q10) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ q10 q58 q11 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q47 j) _ q59 :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q47 * j) _ (fun i => Nat.cast (q2 (q6.run i)) * q10 i) q56 q60 :); have q63 := (Transfer.tr_eq _ _ q62 _ _ _ q46 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q61) :);
          have q133 := (fun (q64 : Reidx q6.stage) (q65 : ∀ (i : ShelfModel.Sample), Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q64.run i))) (q4 (q6.run (q64.run i)))) (q7 (q64.run i))).val = Nat.cast (q7 (q64.run i)).val + q4
          (q6.run (q64.run i)) + Nat.cast (q2 (q6.run (q64.run i))) * q10 (q64.run i)) => have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv (Clock.N c) 2) _ (@Transfer.Prog.models_push _ _ _ _ q28 _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q6) q64)) (@Transfer.tr_std _ ℕ _)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q72 _ (fun i => q2 (q6.run (q64.run i)) / Nat.cast 2) (@Transfer.Prog.models_empty q64.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q72) _ q75 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q73 _ (fun i => Nat.cast (q2 (q6.run (q64.run i)) / Nat.cast 2)) (@Transfer.Prog.models_empty q64.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
          ℤ) (fixed ℤ) _ q47 _ (fun i => Nat.cast (q2 (q6.run (q64.run i)))) (@Transfer.Prog.models_empty q64.stage) (@Transfer.Prog.rep_read _ _ _ _ q28 _ (@hnatCast._proof_1 ℤ instNatCastInt (Clock.N c)) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q6) q64))) :); have q131 := (fun (q66 : ShelfModel.Sample → ℤ) (q67 : Rep q64.stage a q66) =>
          have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul s a) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q66 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ s _ (Rep.reidx q5 q6) q64)) q67) :); have q129 := (fun (q68 : ShelfModel.Sample → ℤ) (q69 : Rep q64.stage k q68) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ k _ q68 q78 q69 :);
          have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q47 k) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q47 * k) _ (fun i => Nat.cast (q2 (q6.run
          (q64.run i))) * q68 i) q77 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q73 (q47 * k)) _ q81 :); have q127 := (fun (q83 : Reidx q64.stage) (q84 : ∀ (i : ShelfModel.Sample), q4 (q6.run
          (q64.run (q83.run i))) * q66 (q83.run i) = Nat.cast (q2 (q6.run (q64.run (q83.run i))) / Nat.cast 2) + Nat.cast (q2 (q6.run (q64.run (q83.run i)))) * q68 (q83.run i)) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q6.run (q64.run (q83.run i)))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q64) q83) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q34) _ (@Transfer.Prog.models_push _ _ _ _ q28 s _ _ q85 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx q5 q6) q64) q83)) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q9 _
          (fun i => Fin (q2 (q6.run (q64.run (q83.run i))))) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_readType _ _ _ q28 _ q85) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :);
          have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q23 _ q9 _ (fun i => Fin (q2 (q6.run (q64.run (q83.run i))))) q87 q88 :); have q90 := (@Transfer.Prog.models_push q83.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 ≃ ρ.2) (HEquiv q9 q9) q40 (jump (Clock.N c) s) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q6.run (q64.run (q83.run i))))⟩, Fin (q2 (q6.run (q64.run (q83.run i))))⟩) (fun i => Std.jumpPerm (q2 (q6.run (q64.run (q83.run i)))) (q4
          (q6.run (q64.run (q83.run i))))) q89 q86 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ z _ (fun i => q7 (q64.run (q83.run i))) q90 (Rep.reidx (Rep.reidx q8 q64) q83) :);
          have q92 := (@Transfer.Prog.models_push q83.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q9 q28 q12 (fun i => ⟨PUnit.unit, q2 (q6.run (q64.run (q83.run i)))⟩) (fun i => DFunLike.coe (Std.jumpPerm (q2 (q6.run (q64.run
          (q83.run i)))) (q4 (q6.run (q64.run (q83.run i))))) (q7 (q64.run (q83.run i)))) q85 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q91) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) q12) _ q92 :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q64.run (q83.run i)))) (q4 (q6.run (q64.run (q83.run i))))) (q7 (q64.run (q83.run i)))).val)
          (@Transfer.Prog.models_empty q83.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q13) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q62 _ (fun i =>
          Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q64.run (q83.run i)))) (q4 (q6.run (q64.run (q83.run i))))) (q7 (q64.run (q83.run i)))).val) (@Transfer.Prog.models_empty q83.stage) q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q66 (q83.run i)) q96 (Rep.reidx q67 q83) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q62 a) _ q97 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q7 (q64.run (q83.run i))).val) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _
          (@Transfer.Prog.models_push _ _ _ q9 q28 z _ _ q85 (Rep.reidx (Rep.reidx q8 q64) q83))) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q103 :);
          have q105 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 (q64.run (q83.run i))).val) (@Transfer.Prog.models_empty q83.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
          ℤ) (fixed ℤ) _ a _ (fun i => q66 (q83.run i)) q105 (Rep.reidx q67 q83) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul (zval z) a) _ q106 :); have q108 := (Transfer.Prog.models_push _
          (fun ρ => ℤ) (fixed ℤ) _ (zval z * a) _ (fun i => Nat.cast (q7 (q64.run (q83.run i))).val * q66 (q83.run i)) (@Transfer.Prog.models_empty q83.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q72 _
          (fun i => q2 (q6.run (q64.run (q83.run i))) / Nat.cast 2) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv (Clock.N c) 2) _
          (@Transfer.Prog.models_push _ _ _ _ q28 _ _ _ q85 (@Transfer.tr_std _ ℕ _))) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q72) _ q109 :); have q111 := (Transfer.Prog.models_push _
          (fun ρ => ℤ) (fixed ℤ) _ q73 _ (fun i => Nat.cast (q2 (q6.run (q64.run (q83.run i))) / Nat.cast 2)) q108 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q99 _ (fun i => Nat.cast (q7 (q64.run
          (q83.run i))).val * q66 (q83.run i) + Nat.cast (q2 (q6.run (q64.run (q83.run i))) / Nat.cast 2)) (@Transfer.Prog.models_empty q83.stage) (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q111) :); have q113 := (Transfer.Prog.models_push _
          (fun ρ => ℤ) (fixed ℤ) _ k _ (fun i => q68 (q83.run i)) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q69 q83) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q10 (q64.run (q83.run i)))
          (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx q11 q64) q83) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q66 (q83.run i)) q114 (Rep.reidx q67 q83) :);
          have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul j a) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (j * a) _ (fun i => q10 (q64.run (q83.run i)) * q66
          (q83.run i)) q113 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd k (j * a)) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q47 _ (fun i => Nat.cast (q2
          (q6.run (q64.run (q83.run i))))) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ q28 _ (@hnatCast._proof_1 ℤ instNatCastInt (Clock.N c)) _ q85) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
          (fixed ℤ) _ q100 _ (fun i => q68 (q83.run i) + q10 (q64.run (q83.run i)) * q66 (q83.run i)) q119 q118 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q47 q100) _ q120 :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q47 * q100) _ (fun i => Nat.cast (q2 (q6.run (q64.run (q83.run i)))) * (q68 (q83.run i) + q10 (q64.run (q83.run i)) * q66 (q83.run i))) q112 q121 :);
          have q123 := (Transfer.tr_eq _ _ _ _ _ _ q98 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q122) :); have q125 := (fun (q124 : ShelfModel.Sample) => q0 _ _ _ _ (q65 (q83.run q124)) _ _ (q84 q124) :); (Transfer.doneBase q83.stage _
          (Transfer.finish _ _ q123 q125) :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ _ _ _ _ q70 q82) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type ℤ) q129 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type ℤ) q131 :) :); (Transfer.dischargeProof _ _ _ hj _ q63 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℤ) q134 :) :);
          (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℤ) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q140 :)
        exact Transfer.doneClose _ _ q142); clear a h h' ne hit s k e z j hj; intro capture s z j hj a k e)
    rw [hj, add_mul, add_mul, e]; ring
  rw [this,u.add_period,u.add_half]

end Beat
end OAI.NumberTheory.EllipticRank.SAM
