-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Spec
public import OAI.NumberTheory.EllipticRank.SAM.Lead

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {c : Clock G} {X Z : C.Obj} {I : NSA.Obj.{0}} [G.Small I]
open scoped Clock
open Hom

theorem legal_phaseShift : Legal (phaseShift c) := by unfold phaseShift; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ)
                                                        (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_2)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_2)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
  (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J_2) ‹Plot x_2›))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ)
  (fun ρ => ℤ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
  ℕ) (legal_auto Transfer.Prog.empty J_2) ‹Plot x_2›)))))))

theorem legal_echo (v : Beat c Z) : Legal (echo (X:=X) (I:=I) v) := by
  unfold echo; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_3) (legal_auto I J_3)) (plot_proof
    fun i => ‹Scale.Small G I›)) (legal_auto X J_3)) (legal_auto Z J_3)) (plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_4) (legal_auto X J_4)) (legal_auto Z J_4)) (legal_auto Z J_4)) (Plot.app
    (v.legal_w J_4) (Plot.app (Plot.app (Plot.app (legal_phaseShift J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app
    (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_4) (legal_auto I J_4)) (legal_auto (fixed ℕ) J_4)) (Plot.app (Plot.asLegal ‹Plot x› J_4)
    (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) ‹Plot x_4›)))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4)
    (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›))

namespace Beat

theorem w_neg_comp (v : Beat c Z) (a : ℤˢ) :
    (v.w (-a)).comp (v.w a) = Hom.id Z := by
  rw [← v.add, show -a+a = 0 by (suffices q0 : ∀ (a : ℤ), -a + a = 0 from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt a) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                      (-a) _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@instAddHy._proof_1 ℤ Int.instAdd (-a) a) _ q7 :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℤ 0) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0
                                      (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q12 :)
                                    exact Transfer.doneClose _ _ q14); clear a; intro a); simp,v.zero]

@[simp] theorem dim_image (v : Beat c Z) (a : ℤˢ) (U : Z.Sub) :
    ((v.w a).image U).dim = U.dim := by
  refine le_antisymm (dim_image_le ..) ?_
  have h := (v.w (-a)).dim_image_le ((v.w a).image U)
  rwa [← image_comp, w_neg_comp, show (Hom.id Z).image U = U by ext; simp [mem_image]] at h

theorem Locks.post {u : Beat c X} {v : Beat c Z} {f : X ⟶ₕ Z} (h : u.Locks v f) (a : ℤˢ) :
    u.Locks v ((v.w a).comp f) := by
  intro b
  rw [Hom.comp_assoc,h,←Hom.comp_assoc,←Hom.comp_assoc (v.w b),←v.add,←v.add,
    show a+b=b+a by (suffices q0 : ∀ (a b : ℤ), a + b = b + a from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd a b) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                          have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2 q9 q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd b a) _ q10 :); have q13 := (fun
                          (q12 : ShelfModel.Sample) => q0 (q2 q12) (q4 q12) :); have q14 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q8 q11) q13 :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _
                          (@Transfer.tr_std q1 Type ℤ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q17 :)
                        exact Transfer.doneClose _ _ q19); clear a b; intro a b); ring]

end Beat

namespace Sync
open Convolution

def nd (i j : ℕ) := i-j + (j-i)
def lag (i j : ℕˢ) : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => nd (delta% (delta% ρ.1).2) (delta% ρ.2) ^ 2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty i) j) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ =>
         nd ρ.1.2 ρ.2 ^ 2 : ((_ : (_ : PUnit.{1}) × ℕ) × ℕ → ℕ)) :) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
       exact Transfer.doneClose _ _ q13))

def A (c : Clock G) (j : ℕˢ) (z : c.Time) :=
  jump c.N (-2 * j * zval z)

def B (c : Clock G) (z : c.Time) :=
  jump c.N (zval z)

theorem legal_A : Legal (A c) := by unfold A; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin ρ.1.2 ≃ Fin ρ.1.2) (fun ρ => Std.jumpPerm ρ.1.2 ρ.2)
                                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (-2)) J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1)))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
  (Clock.N c)) J_1) ‹Plot x_1›)))))))
theorem legal_B : Legal (B c) := by unfold B; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin ρ.1.2 ≃ Fin ρ.1.2) (fun ρ => Std.jumpPerm ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
  Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›)))))

set_option maxHeartbeats 4000000 in
private theorem key (a b z : c.Time) (i j : ℕˢ) :
    ∃ k : ℤˢ,
      zval z * (j:ℤˢ)^2 + phaseShift c (A c j z a) (B c z b) i =
      zval z * lag i j + phaseShift c a b i + c.N*k := by
  obtain ⟨l,L⟩ := zval_jump a (-2 * j * zval z)
  obtain ⟨m,M⟩ := zval_jump b (zval z)
  use l*i + m*(i:ℤˢ)^2
  unfold phaseShift A B
  (suffices q0 : ∀ (capture j : ℕ) (z a : Fin capture) (l : ℤ), Nat.cast (DFunLike.coe (Std.jumpPerm capture (-Nat.cast (nat_lit 2) * Nat.cast j * Nat.cast z.val)) a).val = Nat.cast a.val + -Nat.cast
     (nat_lit 2) * Nat.cast j * Nat.cast z.val + Nat.cast capture * l → ∀ (b : Fin capture) (m : ℤ), Nat.cast (DFunLike.coe (Std.jumpPerm capture
     (Nat.cast z.val)) b).val = Nat.cast b.val + Nat.cast z.val + Nat.cast capture * m → ∀ (i : ℕ), Nat.cast z.val * Nat.cast j ^ OfNat.ofNat (nat_lit 2) + (Nat.cast (DFunLike.coe (Std.jumpPerm capture (-Nat.cast
     (nat_lit 2) * Nat.cast j * Nat.cast z.val)) a).val * Nat.cast i + Nat.cast (DFunLike.coe (Std.jumpPerm capture (Nat.cast z.val)) b).val * Nat.cast i ^ OfNat.ofNat (nat_lit 2)) = Nat.cast z.val * Nat.cast (nd i j ^ OfNat.ofNat
     (nat_lit 2)) + (Nat.cast a.val * Nat.cast i + Nat.cast b.val * Nat.cast i ^ OfNat.ofNat (nat_lit 2)) + Nat.cast capture * (l * Nat.cast i + m * Nat.cast i ^ OfNat.ofNat (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q14 := HFin (Clock.N c)
      have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q16 : (Hy ℤ) := hnatCast j
      let q17 := -2 * q16
      let q18 := q17 * zval z
      let q19 := jump (Clock.N c) q18
      let q20 := HEquiv.eval q19 a
      let q21 := hval q20
      let q38 := HEquiv q14 q14
      let q48 := zval a + q18
      let q49 : (Hy ℤ) := hnatCast (Clock.N c)
      let q71 := jump (Clock.N c) (zval z)
      let q72 := HEquiv.eval q71 b
      let q73 := hval q72
      have q92 := @instAddHy._proof_1 ℤ Int.instAdd (zval b + zval z) (q49 * m)
      have q93 := @instAddHy._proof_1 ℤ Int.instAdd (zval b) (zval z)
      let q108 := q16 ^ 2
      let q109 : (Hy ℤ) := hnatCast q21
      let q110 : (Hy ℤ) := hnatCast i
      let q111 := q109 * q110
      let q112 : (Hy ℤ) := hnatCast q73
      let q113 := q110 ^ 2
      let q114 := q112 * q113
      let q115 := q111 + q114
      have q116 := @instAddHy._proof_1 ℤ Int.instAdd (zval z * q108) q115
      have q124 := @instNPowHy._proof_1 ℤ Int.instMonoid.toNPow 2 q16
      have q164 := @instNPowHy._proof_1 ℤ Int.instMonoid.toNPow 2 q110
      let q171 := zval z * hnatCast (lag i j)
      let q172 := hnatCast (hval a) * q110
      let q173 := hnatCast (hval b) * q113
      let q174 := q172 + q173
      let q175 := q171 + q174
      let q176 := m * q113
      let q177 := l * q110 + q176
      let q178 := q49 * q177
      have q179 := @instMulHy._proof_1 ℤ Int.instMul (zval z) (hnatCast (lag i j))
      have q192 := fun (q180 : ShelfModel.Stage) => have q190 := (fun (q181 : ShelfModel.Sample → ℕ) (q182 : Rep q180 i q181) => have q185 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q181
        (@Transfer.Prog.models_empty q180) q182 :); have q188 := (fun (q183 : ShelfModel.Sample → ℕ) (q184 : Rep q180 j q183) => have q186 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q183 q185 q184 :);
        have q187 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => nd ρ.1.2 ρ.2 ^ 2) _ (fixed ℕ) _ q186 (@Transfer.tr_std q180 Type ℕ) :); (Transfer.doneBase q180 _ q187 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q180 Type ℕ) q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q180 Type ℕ) q190 :)
      have q199 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast (hval a)) q110
      have q207 := @instMulHy._proof_1 ℤ Int.instMul (hnatCast (hval b)) q113
      have q217 := @instAddHy._proof_1 ℤ Int.instAdd (l * q110) q176
      have q256 := fun (q1 : ShelfModel.Stage) => have q254 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q252 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q250 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage z q7) => have q248 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q9.run i)))) (q11 : Rep q9.stage a q10) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :); have q23 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℤ (Nat.cast 2)) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNegHy._proof_1 ℤ Int.instNegInt 2) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-2) _ (fun i => -Nat.cast 2) (@Transfer.Prog.models_empty q9.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt j) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q16 _ (fun i => Nat.cast (q4 (q6.run (q9.run i)))) q25 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul (-2) q16) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q17 _ (fun i => -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q29 :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ (@Transfer.Prog.models_push _ _ _ q14 _ z _ _ q22 (@Rep.reidx _ _ _ z q7 q8 q9)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hval z) _ (fun i => (q7 (q9.run i)).val) (@Transfer.Prog.models_empty q9.stage) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q32 :); have q34 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 (q9.run i)).val) q30 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q17 (zval z)) _ q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q18 _ (fun i => -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i))) * Nat.cast (q7 (q9.run i)).val) q22 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (jump._proof_1 (Clock.N c) q18) _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q2 (q6.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q2 (q6.run (q9.run i)))) q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :);
        have q41 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q14) q14) q19 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q6.run (q9.run i)))⟩, Fin (q2 (q6.run (q9.run i)))⟩) (fun i => Std.jumpPerm (q2 (q6.run
        (q9.run i))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i))) * Nat.cast (q7 (q9.run i)).val)) q40 q37 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ a _ q10 q41 q11 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q19 a) _ q42 :); have q44 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (Clock.N c)) q20 (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run i))⟩) (fun i => DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run i))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i))) * Nat.cast (q7
        (q9.run i)).val)) (q10 i)) q22 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) q20) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => (DFunLike.coe
        (Std.jumpPerm (q2 (q6.run (q9.run i))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i))) * Nat.cast (q7 (q9.run i)).val)) (q10 i)).val) (@Transfer.Prog.models_empty q9.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt q21) _ q46 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q14 _ a _ q10 q22 q11 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) a) _ q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval a) _ (fun i => (q10 i).val) (@Transfer.Prog.models_empty q9.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
        (hval a)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval a) _ (fun i => Nat.cast (q10 i).val) (@Transfer.Prog.models_empty q9.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ q18 _ (fun i => -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i))) * Nat.cast (q7 (q9.run i)).val) q54 q35 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd (zval a) q18) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q48 _ (fun i => Nat.cast (q10 i).val + -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run i))) * Nat.cast (q7 (q9.run i)).val) (@Transfer.Prog.models_empty q9.stage) q56 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (Clock.N c)) _ q22 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q49 _ (fun i => Nat.cast (q2 (q6.run (q9.run i))))
        (@Transfer.Prog.models_empty q9.stage) q58 :); have q246 := (fun (q12 : ShelfModel.Sample → ℤ) (q13 : Rep q9.stage l q12) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ l _ q12 q59 q13 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q49 l) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q49 * l) _ (fun i => Nat.cast (q2 (q6.run
        (q9.run i))) * q12 i) q57 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q48 (q49 * l)) _ q62 :); have q244 := (fun (q64 : Reidx q9.stage) (q65 : ∀ (i : ShelfModel.Sample), Nat.cast
        (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run i)))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run i)))) * Nat.cast (q7 (q9.run (q64.run i))).val)) (q10 (q64.run i))).val = Nat.cast (q10
        (q64.run i)).val + -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run i)))) * Nat.cast (q7 (q9.run (q64.run i))).val + Nat.cast (q2 (q6.run (q9.run (q64.run i)))) * q12 (q64.run i)) => have q242 := (fun (q66 : Reidx q64.stage)
        (q67 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q9.run (q64.run (q66.run i)))))) (q68 : Rep q66.stage b q67) => have q74 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q64) q66 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q6.run (q9.run (q64.run (q66.run i))))) (@Transfer.Prog.models_empty q66.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q2 (q6.run (q9.run (q64.run (q66.run i)))))) (@Transfer.Prog.models_empty q66.stage) q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q2 (q6.run (q9.run (q64.run (q66.run i)))))) q77 q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q14 _ z _
        (fun i => q7 (q9.run (q64.run (q66.run i)))) q75 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q7 q8 q9) q64) q66) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q7 (q9.run (q64.run (q66.run i)))).val) (@Transfer.Prog.models_empty q66.stage) q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run i)))).val) q75 q82 :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (jump._proof_1 (Clock.N c) (zval z)) _ q83 :); have q85 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q38 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q14) q14) q71 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q6.run (q9.run (q64.run
        (q66.run i)))))⟩, Fin (q2 (q6.run (q9.run (q64.run (q66.run i)))))⟩) (fun i => Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run i))))) (Nat.cast (q7 (q9.run (q64.run (q66.run i)))).val)) q78 q84 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ b _ q67 q85 q68 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q71 b) _ q86 :); have q88 := (@Transfer.Prog.models_push q66.stage
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) q72 (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run (q64.run (q66.run i))))⟩) (fun i => DFunLike.coe
        (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run i))))) (Nat.cast (q7 (q9.run (q64.run (q66.run i)))).val)) (q67 i)) q75 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) q72) _ q88 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q73 _ (fun i => (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run i))))) (Nat.cast (q7 (q9.run (q64.run (q66.run i)))).val)) (q67 i)).val)
        (@Transfer.Prog.models_empty q66.stage) q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q73) _ q90 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q14 _ b _ q67 q75 q68 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) b) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval b) _ (fun i => (q67 i).val)
        (@Transfer.Prog.models_empty q66.stage) q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval b)) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval b) _
        (fun i => Nat.cast (q67 i).val) (@Transfer.Prog.models_empty q66.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run i)))).val) q98 q82 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval b + zval z) _ (fun i => Nat.cast (q67 i).val + Nat.cast (q7 (q9.run (q64.run (q66.run i)))).val) (@Transfer.Prog.models_empty q66.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q99) :); have q240 := (fun (q69 : ShelfModel.Sample → ℤ) (q70 : Rep q66.stage m q69) => have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q49 m) _
        (@Transfer.Prog.models_push _ _ _ _ _ m _ q69 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q49 _ _ (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
        (Clock.N c)) _ q75)) q70) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q49 * m) _ (fun i => Nat.cast (q2 (q6.run (q9.run (q64.run (q66.run i))))) * q69 i) q100 q101 :); have q103 := (Transfer.tr_eq _ _
        (zval q72) _ _ _ q91 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q102) :); have q239 := (fun (q104 : Reidx q66.stage) (q105 : ∀ (i : ShelfModel.Sample), Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run
        (q104.run i)))))) (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q67 (q104.run i))).val = Nat.cast (q67 (q104.run i)).val + Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val + Nat.cast (q2 (q6.run (q9.run
        (q64.run (q66.run (q104.run i)))))) * q69 (q104.run i)) => have q117 := (Rep.reidx (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q7 q8 q9) q64) q66) q104 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ _ _ _ _ q74 q104) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2) q14 _ z _ (fun i => q7 (q9.run (q64.run (q66.run (q104.run i))))) q118 q117 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hval z) _ (fun i => (q7 (q9.run (q64.run (q66.run (q104.run i))))).val) (@Transfer.Prog.models_empty q104.stage) q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
        (hval z)) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val) (@Transfer.Prog.models_empty q104.stage) q122 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _
        (@Rep.reidx _ _ _ j _ (Rep.reidx (Rep.reidx q5 q6) q9) q64) q66) q104) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt j) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ q16 _ (fun i => Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))) (@Transfer.Prog.models_empty q104.stage) q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q108 _ (fun i =>
        Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) ^ 2) q123 (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q127) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul
        (zval z) q108) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z * q108) _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run
        (q104.run i)))))) ^ 2) (@Transfer.Prog.models_empty q104.stage) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-2) _ (fun i => -Nat.cast 2) (@Transfer.Prog.models_empty q104.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt 2) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q104.stage) (@Transfer.tr_std _ ℤ _))) :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q16 _ (fun i => Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))) q131 q126 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul (-2) q16) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q17 _ (fun i => -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))))
        (@Transfer.Prog.models_empty q104.stage) q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val) q134 q122 :);
        have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q17 (zval z)) _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q18 _ (fun i => -Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run
        (q64.run (q66.run (q104.run i)))))) * Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val) q118 q136 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (jump._proof_1 (Clock.N c) q18) _ q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))) (@Transfer.Prog.models_empty q104.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q118) :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin
        (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))) q139 q140 :); have q142 := (@Transfer.Prog.models_push q104.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q14) q14) q19 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q6.run (q9.run (q64.run (q66.run
        (q104.run i))))))⟩, Fin (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))⟩) (fun i => Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run
        (q104.run i)))))) * Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) q141 q138 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ a _ (fun i => q10 (q64.run (q66.run (q104.run i)))) q142
        (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q10 q11 q64) q66) q104) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q19 a) _ q143 :);
        have q145 := (@Transfer.Prog.models_push q104.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) q20 (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run
        (q64.run (q66.run (q104.run i)))))⟩) (fun i => DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) * Nat.cast (q7 (q9.run
        (q64.run (q66.run (q104.run i))))).val)) (q10 (q64.run (q66.run (q104.run i))))) q118 q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) q20) _ q145 :); have q147 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) * Nat.cast (q7 (q9.run
        (q64.run (q66.run (q104.run i))))).val)) (q10 (q64.run (q66.run (q104.run i))))).val) (@Transfer.Prog.models_empty q104.stage) q146 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt q21) _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q109 _ (fun i => Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))
        (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) * Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q10 (q64.run (q66.run (q104.run i))))).val)
        (@Transfer.Prog.models_empty q104.stage) q148 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (jump._proof_1 (Clock.N c) (zval z)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q118 q122) :);
        have q156 := (@Transfer.Prog.models_push q104.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q14) q14) q71 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))⟩, Fin (q2 (q6.run (q9.run (q64.run
        (q66.run (q104.run i))))))⟩) (fun i => Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) q141 q155 :); have q157 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q14 _ b _ (fun i => q67 (q104.run i)) q156 (Rep.reidx q68 q104) :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q71 b) _ q157 :);
        have q159 := (@Transfer.Prog.models_push q104.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) q72 (fun i => ⟨PUnit.unit, q2 (q6.run (q9.run
        (q64.run (q66.run (q104.run i)))))⟩) (fun i => DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q67 (q104.run i))) q118 q158 :);
        have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) q72) _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q73 _ (fun i => (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run
        (q66.run (q104.run i)))))) (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q67 (q104.run i))).val) (@Transfer.Prog.models_empty q104.stage) q160 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt q73) _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q112 _ (fun i => Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))
        (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q67 (q104.run i))).val) (@Transfer.Prog.models_empty q104.stage) q162 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q14 _ a _ (fun i => q10 (q64.run
        (q66.run (q104.run i)))) q118 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q10 q11 q64) q66) q104) :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) a) _ q200 :);
        have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval a) _ (fun i => (q10 (q64.run (q66.run (q104.run i)))).val) (@Transfer.Prog.models_empty q104.stage) q201 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt (hval a)) _ q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (hval a)) _ (fun i => Nat.cast (q10 (q64.run (q66.run (q104.run i)))).val)
        (@Transfer.Prog.models_empty q104.stage) q203 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval b) _ (fun i => (q67 (q104.run i)).val) (@Transfer.Prog.models_empty q104.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hval._proof_1 (Clock.N c) b) _ (@Transfer.Prog.models_push _ _ _ q14 _ b _ _ q118 (Rep.reidx q68 q104))) :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
        (hval b)) _ q208 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (hval b)) _ (fun i => Nat.cast (q67 (q104.run i)).val) (@Transfer.Prog.models_empty q104.stage) q209 :); have q218 := (Rep.reidx
        (Rep.reidx (Rep.reidx q13 q64) q66) q104 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ l _ (fun i => q12 (q64.run (q66.run (q104.run i)))) (@Transfer.Prog.models_empty q104.stage) q218 :);
        have q223 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ (fun i => q69 (q104.run i)) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx q70 q104) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ q49 _ (fun i => Nat.cast (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i))))))) (@Transfer.Prog.models_empty q104.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt
        (Clock.N c)) _ q118) :); have q237 := (fun (q106 : ShelfModel.Sample → ℕ) (q107 : Rep q104.stage i q106) => have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q106
        (@Transfer.Prog.models_empty q104.stage) q107 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt i) _ q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q110 _ (fun i =>
        Nat.cast (q106 i)) q149 q151 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q109 q110) _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q111 _ (fun i => Nat.cast
        (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) * Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q10
        (q64.run (q66.run (q104.run i))))).val * Nat.cast (q106 i)) (@Transfer.Prog.models_empty q104.stage) q153 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q110 _ (fun i => Nat.cast (q106 i))
        (@Transfer.Prog.models_empty q104.stage) q151 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q113 _ (fun i => Nat.cast (q106 i) ^ 2) q163 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q165) :);
        have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q112 q113) _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q114 _ (fun i => Nat.cast (DFunLike.coe (Std.jumpPerm (q2
        (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q67 (q104.run i))).val * Nat.cast (q106 i) ^ 2) q154 q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℤ Int.instAdd q111 q114) _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q115 _ (fun i => Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run
        (q104.run i)))))) (-Nat.cast 2 * Nat.cast (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) * Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q10 (q64.run (q66.run (q104.run i))))).val * Nat.cast
        (q106 i) + Nat.cast (DFunLike.coe (Std.jumpPerm (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) (Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val)) (q67 (q104.run i))).val * Nat.cast (q106 i) ^ 2) q130 q169 :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) q150 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (Rep.reidx
        (Rep.reidx q5 q6) q9) q64) q66) q104) :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q192) _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (lag i j) _ (fun i => nd (q106 i)
        (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) ^ 2) (@Transfer.Prog.models_empty q104.stage) q194 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (lag i j)) _ q195 :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (lag i j)) _ (fun i => Nat.cast (nd (q106 i) (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) ^ 2)) q123 q196 :);
        have q198 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q171 _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val * Nat.cast (nd (q106 i) (q4 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) ^ 2))
        (@Transfer.Prog.models_empty q104.stage) (Transfer.Prog.rep_read _ _ _ _ _ q179 _ q197) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q110 _ (fun i => Nat.cast (q106 i)) q204 q151 :);
        have q206 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q172 _ (fun i => Nat.cast (q10 (q64.run (q66.run (q104.run i)))).val * Nat.cast (q106 i)) (@Transfer.Prog.models_empty q104.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q199 _ q205) :); have q211 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q113 _ (fun i => Nat.cast (q106 i) ^ 2) q210 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q165) :);
        have q212 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q173 _ (fun i => Nat.cast (q67 (q104.run i)).val * Nat.cast (q106 i) ^ 2) q206 (Transfer.Prog.rep_read _ _ _ _ _ q207 _ q211) :);
        have q213 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q172 q173) _ q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q174 _ (fun i => Nat.cast (q10 (q64.run (q66.run
        (q104.run i)))).val * Nat.cast (q106 i) + Nat.cast (q67 (q104.run i)).val * Nat.cast (q106 i) ^ 2) q198 q213 :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q171 q174) _ q214 :);
        have q216 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q175 _ (fun i => Nat.cast (q7 (q9.run (q64.run (q66.run (q104.run i))))).val * Nat.cast (nd (q106 i) (q4 (q6.run (q9.run (q64.run (q66.run
        (q104.run i)))))) ^ 2) + (Nat.cast (q10 (q64.run (q66.run (q104.run i)))).val * Nat.cast (q106 i) + Nat.cast (q67 (q104.run i)).val * Nat.cast (q106 i) ^ 2)) (@Transfer.Prog.models_empty q104.stage) q215 :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q110 _ (fun i => Nat.cast (q106 i)) q219 q151 :); have q221 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul l q110) _ q220 :);
        have q222 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (l * q110) _ (fun i => q12 (q64.run (q66.run (q104.run i))) * Nat.cast (q106 i)) (@Transfer.Prog.models_empty q104.stage) q221 :);
        have q224 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q113 _ (fun i => Nat.cast (q106 i) ^ 2) q223 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q165) :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℤ Int.instMul m q113) _ q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q176 _ (fun i => q69 (q104.run i) * Nat.cast (q106 i) ^ 2) q222 q225 :);
        have q228 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q177 _ (fun i => q12 (q64.run (q66.run (q104.run i))) * Nat.cast (q106 i) + q69 (q104.run i) * Nat.cast (q106 i) ^ 2) q227
        (Transfer.Prog.rep_read _ _ _ _ _ q217 _ q226) :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q49 q177) _ q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q178 _
        (fun i => Nat.cast (q2 (q6.run (q9.run (q64.run (q66.run (q104.run i)))))) * (q12 (q64.run (q66.run (q104.run i))) * Nat.cast (q106 i) + q69 (q104.run i) * Nat.cast (q106 i) ^ 2)) q216 q229 :);
        have q231 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd q175 q178) _ q230 :); have q232 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q170) q231 :); have q235 := (fun
        (q233 : ShelfModel.Sample) => q0 _ _ _ _ _ (q65 (q66.run (q104.run q233))) _ _ (q105 q233) (q106 q233) :); (Transfer.doneBase q104.stage _ (Transfer.finish _ _ q232 q235) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q104.stage Type ℕ) q237 :) :); (Transfer.dischargeProof _ _ _ M _ q103 q239 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66.stage Type ℤ) q240 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q6) q9) q64))) q242 :) :);
        (Transfer.dischargeProof _ _ _ L _ (Transfer.tr_eq _ _ (zval q20) _ _ _ q47 q63) q244 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℤ) q246 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q6))) q248 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q250 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q252 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q254 :)
      exact Transfer.doneClose _ _ q256); clear a b z i j l L m M; intro capture j z a l L b m M i)
  have : ((nd i j : ℕ) : ℤ)^2 = ((i:ℤ) - j)^2 := by
    rcases le_total i j with h|h
    · have e : (nd i j : ℤ) = (j:ℤ)-i := by unfold nd; omega
      rw [e]; ring
    have e : (nd i j : ℤ) = (i:ℤ)-j := by unfold nd; omega
    rw [e]
  rw [L,M,Nat.cast_pow,this]; ring

set_option maxHeartbeats 4000000 in
private theorem lag_le {i j : ℕˢ} (hi : (i:ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1)
    (hj : (j:ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1) : lag i j ≤ c.M^2 := by
  have si : i ≤ c.M := by (set_option backward.isDefEq.respectTransparency false in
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
                           let q19 : (Hy ℝ) := hnatCast (Clock.S c)
                           have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) q19 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                           let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                           let q22 : (Hy ℝ) := hnatCast i
                           let q23 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19) (Tropic.fork q4 3 (fun h => q21) fun h =>
                             q22)) }
                           have q24 := Tropic.spot_intro q4 q23 2 (Tropic.Step.cost q4 q19) 7 rfl rfl
                           let q25 := Tropic.Mag.join q4 (hnatCast (Clock.q c)) q19
                           have q26 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q23 1 q19 7 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q4 q19) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q4 q25)
                           have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q26
                           have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 7 rfl rfl))) _ q27
                           have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q18 _ q28
                             (@Tropic.checked q4 q23 _ 7 rfl rfl)
                           let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                           have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q38 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q31)
                           have q39 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q37 q38
                           have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q22 q21) (Tropic.X.NF.atom q4 q22) (Tropic.X.NF.atom q4 q21) q39
                           have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q43 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ)
                             (Tropic.X.NF.setup q4))))
                           have q44 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q42 q43
                           have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q21 q7) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                           have q51 := Tropic.Mag.leftMark q4 q25 (hnatCast (Clock.q c)) q19 (Tropic.Mag.rootMark q4 q25)
                           have q56 := fun (q1 : ¬i ≤ Clock.M c) => have q36 := (fun (q34 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q22 q21)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ i _) (@Tropic.Step.sign_cover q4 _ q34)) :);
                             have q41 := (Tropic.X.D.good _ _ q21 _ _ _ q40 (Classical.byContradiction q36) :); have q49 := (fun (q30 : ¬Tropic.Cmp q4 q5 q21 q22) => have q32 := (Tropic.X.D.small q4 true q21 true q22 (@Cash.Proof.leaf
                             (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q31) (Tropic.X.NF.atom q4 q22) q30 :); have q45 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q32 q33) q41 q44 :);
                             have q46 := (Tropic.X.D.doneNeg _ _ _ _ _ q45 (Tropic.X.NF.atom q4 q21) q37 :); have q47 := (Tropic.Step.sign_zero q4 q21 (Cash.NSARules.nat_nonneg (Clock.M c)) q46 :); (Tropic.Step.cmp_z _ _ _ _ q48 q47 :) :);
                             have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q48) :); have q52 := (Tropic.Mag.weak q4 q23 q25 (hnatCast (Clock.q c)) q22 (Tropic.Pack.spot (Nat.pow 7 4))
                             (Tropic.spot_intro q4 q23 4 q22 7 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q23 0 q7 7 rfl rfl) hi q50 q51 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q23 3 q21 7 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 q22 7 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q4 q25) :);
                             have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q4 q23 3 q21 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))) q18 _
                             (Tropic.Mag.plus _ _ _ _ q52 _ q53) (@Tropic.checked q4 q23 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q54) :)
                           exact Classical.byContradiction q56)
  have sj : j ≤ c.M := by (set_option backward.isDefEq.respectTransparency false in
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
                           let q19 : (Hy ℝ) := hnatCast (Clock.S c)
                           have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) q19 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                           let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                           let q22 : (Hy ℝ) := hnatCast j
                           let q23 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19) (Tropic.fork q4 3 (fun h => q21) fun h =>
                             q22)) }
                           have q24 := Tropic.spot_intro q4 q23 2 (Tropic.Step.cost q4 q19) 7 rfl rfl
                           let q25 := Tropic.Mag.join q4 (hnatCast (Clock.q c)) q19
                           have q26 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q23 1 q19 7 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q4 q19) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q4 q25)
                           have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q26
                           have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 7 rfl rfl))) _ q27
                           have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q18 _ q28
                             (@Tropic.checked q4 q23 _ 7 rfl rfl)
                           let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                           have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q38 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q31)
                           have q39 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q37 q38
                           have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q22 q21) (Tropic.X.NF.atom q4 q22) (Tropic.X.NF.atom q4 q21) q39
                           have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q43 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ)
                             (Tropic.X.NF.setup q4))))
                           have q44 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q42 q43
                           have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q21 q7) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                           have q51 := Tropic.Mag.leftMark q4 q25 (hnatCast (Clock.q c)) q19 (Tropic.Mag.rootMark q4 q25)
                           have q56 := fun (q1 : ¬j ≤ Clock.M c) => have q36 := (fun (q34 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q22 q21)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ j _) (@Tropic.Step.sign_cover q4 _ q34)) :);
                             have q41 := (Tropic.X.D.good _ _ q21 _ _ _ q40 (Classical.byContradiction q36) :); have q49 := (fun (q30 : ¬Tropic.Cmp q4 q5 q21 q22) => have q32 := (Tropic.X.D.small q4 true q21 true q22 (@Cash.Proof.leaf
                             (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q31) (Tropic.X.NF.atom q4 q22) q30 :); have q45 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q32 q33) q41 q44 :);
                             have q46 := (Tropic.X.D.doneNeg _ _ _ _ _ q45 (Tropic.X.NF.atom q4 q21) q37 :); have q47 := (Tropic.Step.sign_zero q4 q21 (Cash.NSARules.nat_nonneg (Clock.M c)) q46 :); (Tropic.Step.cmp_z _ _ _ _ q48 q47 :) :);
                             have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q48) :); have q52 := (Tropic.Mag.weak q4 q23 q25 (hnatCast (Clock.q c)) q22 (Tropic.Pack.spot (Nat.pow 7 4))
                             (Tropic.spot_intro q4 q23 4 q22 7 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q23 0 q7 7 rfl rfl) hj q50 q51 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q23 3 q21 7 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 q22 7 rfl rfl) (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q4 q25) :);
                             have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q4 q23 3 q21 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))) q18 _
                             (Tropic.Mag.plus _ _ _ _ q52 _ q53) (@Tropic.checked q4 q23 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q54) :)
                           exact Classical.byContradiction q56)
  (suffices q0 : ∀ {i : ℕ} (capture : ℕ), i ≤ capture → ∀ {j : ℕ}, j ≤ capture → nd i j ^ 2 ≤ capture ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q18 : ShelfModel.Stage) => have q28 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q18 i q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q19 (@Transfer.Prog.models_empty q18) q20 :);
        have q26 := (fun (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q18 j q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q21 q23 q22 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        nd ρ.1.2 ρ.2 ^ 2) _ (fixed ℕ) _ q24 (@Transfer.tr_std q18 Type ℕ) :); (Transfer.doneBase q18 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q26 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q28 :)
      have q35 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (Clock.M c)
      have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q46 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (Clock.M c) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q7 :); have q45 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q43 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage j q11) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q4 (q9.run i)) q13
        (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q42 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample), q11 (q16.run i) ≤ q4 (q9.run (q16.run i))) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q11 (q16.run i)) q31 (Rep.reidx q12 q16) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (lag i j) _ (fun i => nd (q2 (q9.run (q16.run i))) (q11 (q16.run i)) ^ 2) (@Transfer.Prog.models_empty q16.stage) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q4
        (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q9) q16) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c ^ 2) _ (fun i => q4 (q9.run (q16.run i)) ^ 2) q34
        (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q36) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 _ (q10 (q16.run q39)) (q17 q39) :);
        (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeProof _ _ _ sj _ q15 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q43 :) :);
        (Transfer.dischargeProof _ _ _ si _ q8 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
      exact Transfer.doneClose _ _ q50); clear i j hi hj si sj; intro i capture si j sj)
  gcongr
  unfold nd; omega

/-- Vary tones along direction (-2j,1) (using the number of j),
giving delays squared distance
to j up to a global rotation. -/
theorem along (u : Beat c X) (v : Beat c Z) (num : I ⟶ᵢ fixed ℕ)
    (f : I → (X ⟶ₕ Z)) (U : X.Sub)
    (nj : ∀ i j, num i = num j → i = j)
    (nn : ∀ i, (num i : ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1)
    (lf : Legal f) (hl : ∀ i, u.Locks v (f i)) (hu : u.Stable U)
    (j : I) (a b : c.Time) :
    G.res c.T * ((f j).image U).dim ≤ G.res c.N *
    ravg fun z => ((echo v num f (A c (num j) z a) (B c z b)).image U).dim := by
  let d (i : I) := lag (num i) (num j)
  let g (i : I) := (v.w (phaseShift c a b (num i))).comp (f i)
  have good : Good c d g u v := {
    bound i := lag_le (nn i) (nn j)
    lock i := (hl i).post _
    ld := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => nd ρ.1.2 ρ.2 ^ 2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const num J) ‹Plot x›)) (legal_auto (ieval num j) J))
    lf := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto Z J)) (Plot.app (v.legal_w J) (Plot.app (Plot.app (Plot.app
               (legal_phaseShift J) (legal_auto a J)) (legal_auto b J)) (Plot.app (legal_ieval_const num J) ‹Plot x›)))) (Plot.app (lf J) ‹Plot x›) }

  have hz : d j = 0 := by unfold d; (suffices q0 : ∀ {I : Type} (num : I → ℕ) (j : I), nd (num j) (num j) ^ 2 = 0 from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        let q16 := ieval num j
                                        have q26 := fun (q13 : ShelfModel.Stage) => have q24 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13 q16 q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ q14
                                          (@Transfer.Prog.models_empty q13) q15 :); have q22 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q13 q16 q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                          (fixed ℕ) _ q16 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => nd ρ.1.2 ρ.2 ^ 2) _ (fixed ℕ) _ q20 (@Transfer.tr_std q13 Type ℕ) :); (Transfer.doneBase q13 _ q21 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q24 :)
                                        have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4
                                          (@Transfer.tr_std q1 Type ℕ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q42 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ)
                                          (q9 : Rep q7.stage num q8) => have q40 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage j q11) =>
                                          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                          (Rep.reidx q3 q7) q10) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q27 (@Transfer.tr_std q10.stage Type ℕ) :);
                                          have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ num _ (fun i => q8 (q10.run i)) q28 (Rep.reidx q9 q10) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ρ.1.1.2) I _ j _ q11 q29 q12 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) num j) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _
                                          (fun i => q8 (q10.run i) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => q8 (q10.run i)
                                          (q11 i)) q32 q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q33 :); have q35 := (Transfer.tr_eq _ _ (lag q16 q16) _ _ _ q34 (@Transfer.tr_std q10.stage ℕ 0) :);
                                          have q38 := (fun (q36 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run q36))) (q8 (q10.run q36)) (q11 q36) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q35 q38) :) :);
                                          (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q40 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q6 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :)
                                        exact Transfer.doneClose _ _ q46); rename_i qc0; clear I qc0 along num f nj nn lf hl j d g good; intro I num j); simp [nd]
  have hd (i) (ne : i ≠ j) : d i ≠ 0 := by
    have e : num i ≠ num j := fun h => ne (nj i j h)
    unfold d; (suffices q0 : ∀ {I : Type} (num : I → ℕ) (i j : I), ¬num i = num j → ¬nd (num i) (num j) ^ 2 = 0 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q38 := fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 (ieval num i) q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval num i) _ q27
                    (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26 (ieval num j) q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                    (ieval num j) _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => nd ρ.1.2 ρ.2 ^ 2) _ (fixed ℕ) _ q32 (@Transfer.tr_std q26 Type ℕ) :); (Transfer.doneBase q26 _ q33 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q36 :)
                  have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :);
                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q58 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ) (q9 : Rep q7.stage num q8) => have q56 := (fun
                    (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i))) (q12 : Rep q10.stage i q11) => have q54 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i))))
                    (q15 : Rep q13.stage j q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                    (Rep.reidx (Rep.reidx q3 q7) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q16 (@Transfer.tr_std q13.stage Type ℕ) :);
                    have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ num _ (fun i => q8 (q10.run (q13.run i))) q17 (Rep.reidx (Rep.reidx q9 q10) q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.1.2) I _ i _ (fun i => q11 (q13.run i)) q18 (Rep.reidx q12 q13) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) num i) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.1.2) I _ j _ q14 q18 q15 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) num j) _ q21 :); have q23 := (Transfer.tr_eq _ _ (ieval num i) (ieval num j) _ _ q20 q22 :); have q52 := (fun
                    (q24 : Reidx q13.stage) (q25 : ∀ (i : ShelfModel.Sample), ¬q8 (q10.run (q13.run (q24.run i))) (q11 (q13.run (q24.run i))) = q8 (q10.run (q13.run (q24.run i))) (q14 (q24.run i))) => have q39 := (Rep.reidx (Rep.reidx
                    (Rep.reidx (Rep.reidx q3 q7) q10) q13) q24 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q10.run (q13.run (q24.run i)))))
                    (@Transfer.Prog.models_empty q24.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q40 (@Transfer.tr_std q24.stage Type ℕ) :);
                    have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℕ)) _ num _ (fun i => q8 (q10.run (q13.run (q24.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q13) q24) :);
                    have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ (fun i => q11 (q13.run (q24.run i))) q42 (Rep.reidx (Rep.reidx q12 q13) q24) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                    (fixed ℕ) num i) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval num i) _ (fun i => q8 (q10.run (q13.run (q24.run i))) (q11 (q13.run (q24.run i))))
                    (@Transfer.Prog.models_empty q24.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval num j) _ (fun i => q8 (q10.run (q13.run (q24.run i))) (q14 (q24.run i))) q45
                    (@Transfer.Prog.rep_read _ _ _ _ _ _ (@ieval._proof_1 I (fixed ℕ) num j) _ (@Transfer.Prog.models_push _ _ _ I _ j _ _ q42 (@Rep.reidx _ I _ j q14 q15 q24))) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Transfer.doneClose _ _ q38) _ q46 :); have q48 := (Transfer.tr_eq _ _ (lag (ieval num i) (ieval num j)) _ _ _ q47 (@Transfer.tr_std q24.stage ℕ 0) :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 _ _ _ (q25 q49) :);
                    have q51 := (Transfer.finish _ _ (Transfer.tr_not _ _ q48) q50 :); (Transfer.doneBase q24.stage _ q51 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_not _ _ q23) q52 :) :); (Transfer.discharge _ _ _ _ _
                    (Rep.reidx (Rep.reidx q3 q7) q10) q54 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q56 :) :); (Transfer.discharge _ _ (Arr I (fixed ℕ)) _ _ q6 q58 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
                  exact Transfer.doneClose _ _ q62); rename_i qc0; clear I qc0 along num f nj nn lf hl j d g good hz i ne e; intro I num i j e); unfold nd
    exact pow_ne_zero _ (by omega)
  have k (z : c.Time) :
      tuned c v d g z =
      (v.w (zval z * (num j : ℤˢ)^2)).comp
        (echo v num f (A c (num j) z a) (B c z b)) := by
    unfold tuned g d echo
    rw [comp_sum (hf := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto Z J)) (Plot.app (v.legal_w J) (Plot.app (Plot.app
                             (Plot.app (legal_phaseShift J) (legal_auto (HEquiv.eval (A c (ieval num j) z) a) J)) (legal_auto (HEquiv.eval (B c z) b) J)) (Plot.app (legal_ieval_const num J) ‹Plot x›)))) (Plot.app (lf J) ‹Plot x›))]
    apply Hom.sum_congr; intro i
    obtain ⟨m,e⟩ := key a b z (num i) (num j)
    rw [← Hom.comp_assoc,← Hom.comp_assoc (v.w (zval z * (num j : ℤˢ)^2)),← v.add,← v.add,e,
      Beat.add_period]
  have h := good.leading j hz hd U hu
  simp only [k,image_comp,Beat.dim_image] at h
  simpa only [g,image_comp,Beat.dim_image] using h

private theorem rotate {W : NSA.Obj.{0}} [Testable W] [Nonempty W]
    (L R : W → HPerm W) (F : W → W → G.R)
    (l : Legal L) (r : Legal R) (f : Legal F) :
    ravg (fun a => ravg (F a)) =
      ravg (fun a => ravg (fun b => ravg fun z => F (L z a) (R z b))) := by
  symm
  calc
    _ = ravg fun a => ravg fun z => ravg (F (L z a)) := by
      (suffices q0 : ∀ (i : NSA.Obj.El W), (ravg fun b => ravg fun z => F (HEquiv.eval (L z) i) (HEquiv.eval (R z) b)) = ravg fun z => ravg (F (HEquiv.eval (L z) i)) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2
          let q4 : (Space.{1}) := internalSpace Dyn
          have q34 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
          let q35 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W
          let q48 := Space.witness q4
          have q51 := @instHFiniteOfTestable _ qi1
          have q53 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
            (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q50 := (fun (q13 : Probe) (q14 : NSA.Obj.El
            (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El W) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q13 :); have q19 := (plot_proof (fun
            (q18 : NSA.Obj.El q13.obj) => qi1) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q17) (fun (q18 : NSA.Obj.El q13.obj) => qi1) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) =>
            @instHFiniteOfTestable _ qi1 :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi2) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun
            (q24 : NSA.Obj.El q13.obj) => qi2) q25 :); have q47 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El W) (q30 : Plot q29) => have q33 := (fun (q31 : NSA.Obj.El q27.obj) =>
            @HEquiv.eval._proof_1 W W (L (q29 q31)) (q2 (ieval q14 (ieval q28 q31))) :); have q36 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q34 q35 q27) (Plot.app (l q27) q30) :); have q37 := (Plot.app
            (@legal_ieval_const q27.obj q13.obj q28 q27) (plot_id q27) :); have q38 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q27) q37 :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q36 (Plot.app
            (Plot.asLegal q3 q27) q38) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (f q27) (fun i => HEquiv.eval (L (q29 i)) (q2 (ieval q14 (ieval q28 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q39) :); have q43 := (fun
            (q41 : NSA.Obj.El q27.obj) => @HEquiv.eval._proof_1 W W (R (q29 q41)) (q15 (ieval q28 q41)) :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q34 q35 q27) (Plot.app (r q27) q30) :);
            have q45 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q44 (Plot.app (Plot.asLegal q16 q27) q37) :); (@Plot.app _ _ _ _ _ _ _ _ q40 (fun i => HEquiv.eval (R (q29 i)) (q15 (ieval q28 i)))
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q45) :) :); have q49 := (@plot_fun q13 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q48 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
            (fun i z => F (HEquiv.eval (L z) (q2 (ieval q14 i))) (HEquiv.eval (R z) (q15 i))) q47 :); (Plot.app q26 q49 :) :); have q52 := (@plot_fun q1 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q48 (fun i =>
            instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => ravg fun z => F (HEquiv.eval (L z) (q2 i)) (HEquiv.eval (R z) b)) q50 :); (Plot.app q12 q52 :)
          have q54 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q48 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun b => ravg fun z => F (HEquiv.eval (L z) i) (HEquiv.eval
            (R z) b)) q53
          let q55 := HDist.measure (HDist.unif W)
          have q56 := @HMeasure.slim_of_testable _ q55 qi1
          have q57 := @instModMassMeasure W G (HDist.unif W)
          have q58 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q55) (fun i => ravg fun b => ravg fun z => F (HEquiv.eval (L z) i) (HEquiv.eval (R z) b)) q54
          have q95 := fun (q59 : Probe) (q60 : NSA.Obj.El q59.obj → NSA.Obj.El W) (q61 : Plot q60) => have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q59 :); have q64 := (plot_proof (fun
            (q63 : NSA.Obj.El q59.obj) => qi1) :); have q65 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q59) q62) (fun (q63 : NSA.Obj.El q59.obj) => qi1) q64 :); have q67 := (plot_proof (fun (q66 : NSA.Obj.El q59.obj) =>
            q51) :); have q68 := (@Plot.app _ _ _ _ _ _ _ _ q65 (fun (q66 : NSA.Obj.El q59.obj) => q51) q67 :); have q70 := (plot_proof (fun (q69 : NSA.Obj.El q59.obj) => qi2) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ q68 (fun
            (q69 : NSA.Obj.El q59.obj) => qi2) q70 :); have q93 := (fun (q72 : Probe) (q73 : NSA.Obj.El (Arr q72.obj q59.obj)) (q74 : NSA.Obj.El q72.obj → NSA.Obj.El W) (q75 : Plot q74) => have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl
            (GermKit.U.standard Type)) W q72 :); have q78 := (plot_proof (fun (q77 : NSA.Obj.El q72.obj) => qi1) :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q72) q76) (fun (q77 : NSA.Obj.El q72.obj) =>
            qi1) q78 :); have q81 := (plot_proof (fun (q80 : NSA.Obj.El q72.obj) => q51) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ q79 (fun (q80 : NSA.Obj.El q72.obj) => q51) q81 :); have q84 := (plot_proof (fun
            (q83 : NSA.Obj.El q72.obj) => qi2) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun (q83 : NSA.Obj.El q72.obj) => qi2) q84 :); have q88 := (fun (q86 : NSA.Obj.El q72.obj) => @HEquiv.eval._proof_1 W W (L (q74 q86)) (q60
            (ieval q73 q86)) :); have q89 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q34 q35 q72) (Plot.app (l q72) q75) :); have q90 := (Plot.app (@legal_ieval_const q72.obj q59.obj q73 q72) (plot_id q72) :);
            have q91 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q89 (Plot.app (Plot.asLegal q61 q72) q90) :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ (f q72) (fun i => HEquiv.eval (L (q74 i)) (q60 (ieval q73 i)))
            (@Transfer.Prog.plot_read _ _ _ _ _ _ q88 q91) :); (Plot.app q85 q92 :) :); have q94 := (@plot_fun q59 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) q4 q48 (fun i => instLawElInternalSpaceDyn W) (fun i x =>
            Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => ravg (F (HEquiv.eval (L z) (q60 i)))) q93 :); (Plot.app q71 q94 :)
          have q96 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) q4 q48 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun z => ravg (F (HEquiv.eval (L z) i))) q95
          have q97 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q55) (fun i => ravg fun z => ravg (F (HEquiv.eval (L z) i))) q96
          have q98 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q56 q57 _ (@instSupportSupp W q55)
          have q99 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q58 q97 True.intro q0)); intro
      rw [ravg_swap (hf := by rename_i p4_1 p4_2 p4_3; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (f J_1) (Transfer.Prog.plot_read
                                ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
                                (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_1) (Plot.app (l J_1) ‹Plot x_1›)) (legal_auto p4_3 J_1)))) (Transfer.Prog.plot_read
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_1) (Plot.app (r J_1) ‹Plot x_1›)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))) _]
      (suffices q0 : (by rename_i qi1 qi2 qi3; exact (∀ (i : NSA.Obj.El W), (ravg fun i_1 => F (HEquiv.eval (L i) qi3) (HEquiv.eval (R i) i_1)) = ravg (F (HEquiv.eval (L i) qi3))) : Prop) from (by
          rename_i qi1 qi2 qi3
          set_option backward.isDefEq.respectTransparency false in
          have q18 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
          let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W
          let q33 := Space.witness (internalSpace Dyn)
          have q35 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q1 :); have q6 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
            (@legal_ravg G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => qi1)) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
            have q10 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q6 q8 (plot_proof q8)) (fun (q9 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi2)) :); have q32 := (fun (q11 : Probe)
            (q12 : NSA.Obj.El (Arr q11.obj q1.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El W) (q14 : Plot q13) => have q17 := (fun (q15 : NSA.Obj.El q11.obj) => @HEquiv.eval._proof_1 W W (L (q2 (ieval q12 q15))) qi3 :);
            have q20 := (Plot.app (@legal_ieval_const q11.obj q1.obj q12 q11) (plot_id q11) :); have q21 := (Plot.app (l q11) (Plot.app (Plot.asLegal q3 q11) q20) :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
            (@legal_auto _ _ _ q18 q19 q11) q21 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q22 (@legal_auto _ _ _ (NSA.instAllLegalEl W) qi3 q11) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ (f q11) (fun i => HEquiv.eval (L
            (q2 (ieval q12 i))) qi3) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q23) :); have q27 := (fun (q25 : NSA.Obj.El q11.obj) => @HEquiv.eval._proof_1 W W (R (q2 (ieval q12 q25))) (q13 q25) :); have q28 := (Plot.app (r q11) (Plot.app
            (Plot.asLegal q3 q11) q20) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q18 q19 q11) q28 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q29 q14 :);
            (@Plot.app _ _ _ _ _ _ _ _ q24 (fun i => HEquiv.eval (R (q2 (ieval q12 i))) (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q30) :) :); have q34 := (@plot_fun q1 (fun i => NSA.Obj.El W) (fun i x => Scale.R G)
            (internalSpace Dyn) q33 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => F (HEquiv.eval (L (q2 i)) qi3) (HEquiv.eval (R (q2 i)) i_1)) q32 :); (Plot.app q10 q34 :)
          have q36 := @instHFiniteOfTestable _ qi1
          have q37 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q33 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => F (HEquiv.eval (L i) qi3) (HEquiv.eval
            (R i) i_1)) q35
          let q38 := HDist.measure (HDist.unif W)
          have q39 := @HMeasure.slim_of_testable _ q38 qi1
          have q40 := @instModMassMeasure W G (HDist.unif W)
          have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q38) (fun i => ravg fun i_1 => F (HEquiv.eval (L i) qi3) (HEquiv.eval (R i) i_1)) q37
          have q60 := fun (q42 : Probe) (q43 : NSA.Obj.El q42.obj → NSA.Obj.El W) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q42 :); have q47 := (plot_proof (fun
            (q46 : NSA.Obj.El q42.obj) => qi1) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q42) q45) (fun (q46 : NSA.Obj.El q42.obj) => qi1) q47 :); have q50 := (plot_proof (fun (q49 : NSA.Obj.El q42.obj) => q36) :);
            have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 (fun (q49 : NSA.Obj.El q42.obj) => q36) q50 :); have q53 := (plot_proof (fun (q52 : NSA.Obj.El q42.obj) => qi2) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun
            (q52 : NSA.Obj.El q42.obj) => qi2) q53 :); have q56 := (fun (q55 : NSA.Obj.El q42.obj) => @HEquiv.eval._proof_1 W W (L (q43 q55)) qi3 :); have q57 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
            (@legal_auto _ _ _ q18 q19 q42) (Plot.app (l q42) q44) :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q57 (@legal_auto _ _ _ (NSA.instAllLegalEl W) qi3 q42) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ (f q42)
            (fun i => HEquiv.eval (L (q43 i)) qi3) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q58) :); (Plot.app q54 q59 :)
          have q61 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q33 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg (F (HEquiv.eval (L i) qi3))) q60
          have q62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q38) (fun i => ravg (F (HEquiv.eval (L i) qi3))) q61
          have q63 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q39 q40 _ (@instSupportSupp W q38)
          have q64 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q41 q62 True.intro q0)); intro z
      exact ravg_equiv (hf := by rename_i p4_1 p4_2 p4_3; exact fun I => Plot.app (f I) (legal_auto (HEquiv.eval (L z) p4_3) I)) (R z) _
    _ = _ := by
      rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto W J_1)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i =>
                                instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (Plot.app (f J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ =>
        ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) J_1) (Plot.app (l J_1) ‹Plot x_1›)) (Plot.app
        (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) _]
      trans ravg (fun _ : W => ravg (fun a => ravg (F a)))
      · (suffices q0 : ∀ (i : NSA.Obj.El W), (ravg fun i_1 => ravg (F (HEquiv.eval (L i) i_1))) = ravg fun a => ravg (F a) from (by
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2
            have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
            let q36 : (Space.{1}) := Space.witness (internalSpace Dyn)
            have q37 := @instHFiniteOfTestable _ qi1
            have q39 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El W) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q1 :); have q6 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
              (@legal_ravg.{0} G q1) q4) (fun (q5 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q5 : NSA.Obj.El q1.obj) => qi1)) :); have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
              have q10 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q6 q8 (plot_proof q8)) (fun (q9 : NSA.Obj.El q1.obj) => qi2) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi2)) :); have q35 := (fun (q11 : Probe)
              (q12 : NSA.Obj.El (Arr q11.obj q1.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El W) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) W q11 :); have q17 := (plot_proof (fun
              (q16 : NSA.Obj.El q11.obj) => qi1) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q11) q15) (fun (q16 : NSA.Obj.El q11.obj) => qi1) q17 :); have q20 := (fun (q19 : NSA.Obj.El q11.obj) =>
              @instHFiniteOfTestable _ qi1 :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ q18 q20 (plot_proof q20) :); have q23 := (plot_proof (fun (q22 : NSA.Obj.El q11.obj) => qi2) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun
              (q22 : NSA.Obj.El q11.obj) => qi2) q23 :); have q27 := (fun (q25 : NSA.Obj.El q11.obj) => @HEquiv.eval._proof_1 W W (L (q2 (ieval q12 q25))) (q13 q25) :); have q29 := (@legal_auto _ _ _ q28 (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty W) W) q11 :); have q30 := (Plot.app
              (@legal_ieval_const q11.obj q1.obj q12 q11) (plot_id q11) :); have q31 := (Plot.app (l q11) (Plot.app (Plot.asLegal q3 q11) q30) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q29 q31 :);
              have q33 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q32 q14 :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (f q11) (fun i => HEquiv.eval (L (q2 (ieval q12 i))) (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q33) :);
              (Plot.app q24 q34 :) :); have q38 := (@plot_fun q1 (fun i => NSA.Obj.El W) (fun i x => Scale.R G) (internalSpace Dyn) q36 (fun i => instLawElInternalSpaceDyn W) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
              (fun i i_1 => ravg (F (HEquiv.eval (L (q2 i)) i_1))) q35 :); (Plot.app q10 q38 :)
            have q40 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg (F (HEquiv.eval (L i) i_1))) q39
            let q41 := HDist.measure (HDist.unif W)
            have q42 := @HMeasure.slim_of_testable _ q41 qi1
            have q43 := @instModMassMeasure W G (HDist.unif W)
            have q44 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q41) (fun i => ravg fun i_1 => ravg (F (HEquiv.eval (L i) i_1))) q40
            have q49 := fun (q45 : Probe) (q46 : NSA.Obj.El q45.obj → NSA.Obj.El W) (q47 : Plot q46) => @legal_auto _ _ _ (Scale.instAllLegalR G) (ravg fun a => ravg (F a)) q45
            have q50 := @legal_fun (NSA.Obj.El W) (fun x => Scale.R G) (internalSpace Dyn) q36 (instLawElInternalSpaceDyn W) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun a => ravg (F a)) q49
            have q51 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El W) ravg (instSummatorRElReval q41) (fun i => ravg fun a => ravg (F a)) q50
            have q52 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q42 q43 _ (@instSupportSupp W q41)
            have q53 := @Scale.instIsStrictOrderedRingR G
            exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q44 q51 True.intro q0)); intro z
        exact ravg_equiv (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto W J)) (plot_proof fun i => ‹Testable W›)) (plot_proof fun i => instHFiniteOfTestable))
                                     (plot_proof fun i => ‹Nonempty (NSA.Obj.El W)›)) (Plot.app (f J) ‹Plot x›)) (L z) (fun a => ravg (F a))
      simp

end Sync

open Sync in
/-- Parabolic synchronization contract. -/
theorem synchrony (c : Clock G) (C : HX G kx) : Synchrony c C := by
  intro _ _ X Z I _ u v num f U nj nn lf hl hu small j
  have small' : ((f j).image U).dim ≼ₐ[c.d] 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Sub.dim (image (f j) U)
     have q4 := @Scale.instIsStrictOrderedRingR G
     let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := Tropic.Op.sub q5 q2 (Sub.dim U)
     let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Sub.dim U) fun h => q10) }
     have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (Sub.dim U)) (@dim_image_le G kx C X Z (f j) U)
     have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
     let q19 := Scale.res G (hnatCast (Clock.q c))
     have q27 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q29 := fun (q1 : ¬Grow (Clock.d c) q2 1) => have q20 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (@Sub.dim_nonneg G kx C Z (image (f j) U)) q17 :);
       (Tropic.Step.cmp_z q5 q19 q2 q6 q1 q18 :) :); have q22 := (fun (q9 : ¬Tropic.Promo q5 true q2 (Sub.dim U)) => have q12 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 (Sub.dim U) 7 rfl rfl) q9 :);
       have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
       (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :);
       (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q20 :) :);
       have q23 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22) :); have q24 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q23 (Tropic.Step.cmp_z q5 q19 q2 q6 q1) :); have q25 := (Tropic.Mag.weak q5 q11 q19 q19
       (Sub.dim U) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q5 q11 2 (Sub.dim U) 7 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) small q24 (Tropic.Mag.rootMark q5 q19) :);
       have q26 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 (Sub.dim U) 7 rfl rfl) q23 (Tropic.Step.cmp_z q5 q19 q2 q6 q1) (Tropic.Mag.twoMark q5 q19) :);
       have q28 := (Tropic.Mag.forceOut q5 q11 q19 q19 q6 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))
       (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
     exact Classical.byContradiction q29)
  apply Clock.lost _ small'
  rw [rotate (l := by exact fun I_1 => Plot.app (legal_A I_1) (legal_auto (ieval num j) I_1)) (r := by exact fun I => legal_B I)
    (f := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto Z J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J_1) (legal_auto X J_1)) (legal_auto Z J_1))
    (Plot.app (Plot.app (Plot.app (Plot.app (legal_echo v J_1) (legal_auto num J_1)) (lf J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto U J_1))) (A c (num j)) (B c)
    (fun a b => ((echo v num f a b).image U).dim)]
  (suffices q0 : ∀ (i : NSA.Obj.El (Clock.Time c)), @LE.le (Scale.R G) _ (Scale.res G (hnatCast (Clock.T c)) * Sub.dim (image (f j) U)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res G (hnatCast (Clock.N c))) (@ravg G
     (Clock.Time c) instHFiniteOfTestable _ (fun (b : NSA.Obj.El (Clock.Time c)) => @ravg G (Clock.Time c) instHFiniteOfTestable _ (fun (z : NSA.Obj.El (Clock.Time c)) => @Sub.dim G kx C Z (@image G kx C X Z (@echo G kx C c X Z I _ v num f
     (@HEquiv.eval (Clock.Time c) (Clock.Time c) (A c (ieval num j) z) i) (@HEquiv.eval (Clock.Time c) (Clock.Time c) (B c z) b)) U))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q1 := Clock.Time c
      have q2 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi1)
      let q3 := HDist.measure (HDist.unif q1)
      have q4 := @HMeasure.slim_of_testable _ q3 (@Scale.Small.testable _ _ qi1)
      have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G (hnatCast (Clock.T c)) * Sub.dim (image (f j) U)) rfl
      have q44 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q61 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q65 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El q1) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q1 q6 :); have q11 := (fun (q10 : NSA.Obj.El q6.obj) =>
        @Scale.Small.testable _ _ qi1 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q6) q9) q11 (plot_proof q11) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q6.obj) => q2) (plot_proof (fun
        (q13 : NSA.Obj.El q6.obj) => q2)) :); have q16 := (plot_proof (fun (q15 : NSA.Obj.El q6.obj) => qi2) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun (q15 : NSA.Obj.El q6.obj) => qi2) q16 :); have q63 := (fun (q18 : Probe)
        (q19 : NSA.Obj.El (Arr q18.obj q6.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El q1) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q1 q18 :); have q24 := (fun
        (q23 : NSA.Obj.El q18.obj) => @Scale.Small.testable _ _ qi1 :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q18) q22) q24 (plot_proof q24) :); have q27 := (plot_proof (fun (q26 : NSA.Obj.El q18.obj) =>
        q2) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun (q26 : NSA.Obj.El q18.obj) => q2) q27 :); have q30 := (plot_proof (fun (q29 : NSA.Obj.El q18.obj) => qi2) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q28 (fun
        (q29 : NSA.Obj.El q18.obj) => qi2) q30 :); have q60 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q18.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El q1) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) Z q32 :); have q37 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q32 :); have q38 := (Plot.app (Plot.app (@legal_image G kx C q32) q37) q36 :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (Arr I (fixed ℕ))) num q32 :); have q40 := (Plot.app (@legal_echo _ kx C c X Z _ qi3 v q32) q39 :); have q43 := (fun (q41 : NSA.Obj.El q32.obj) => @HEquiv.eval._proof_1 q1 q1 (A c (ieval num j) (q34 q41)) (q7 (ieval q19
        (ieval q33 q41))) :); have q45 := (@legal_auto _ _ _ q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q1) q1) q32 :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) (ieval num j) q32 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q45 (Plot.app (Plot.app
        (@legal_A G c q32) q46) q35) :); have q48 := (Plot.app (@legal_ieval_const q32.obj q18.obj q33 q32) (plot_id q32) :); have q49 := (Plot.app (@legal_ieval_const q18.obj q6.obj q19 q32) q48 :); have q50 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.1.2) q47 (Plot.app (Plot.asLegal q8 q32) q49) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q40 (lf q32)) (fun i => HEquiv.eval (A c (ieval num j) (q34 i)) (q7 (ieval q19 (ieval q33 i))))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q50) :); have q54 := (fun (q52 : NSA.Obj.El q32.obj) => @HEquiv.eval._proof_1 q1 q1 (B c (q34 q52)) (q20 (ieval q33 q52)) :); have q55 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) q45 (Plot.app (@legal_B G c q32) q35) :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q55 (Plot.app (Plot.asLegal q21 q32) q48) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q51 (fun i => HEquiv.eval (B c
        (q34 i)) (q20 (ieval q33 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q56) :); have q58 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C X) U q32 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q32) q36) (Plot.app
        (Plot.app q38 q57) q58) :) :); have q62 := (@plot_fun q18 (fun i => NSA.Obj.El q1) (fun i x => Scale.R G) (internalSpace Dyn) q61 (fun i => instLawElInternalSpaceDyn q1) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i z => Sub.dim (image (echo v num f (HEquiv.eval (A c (ieval num j) z) (q7 (ieval q19 i))) (HEquiv.eval (B c z) (q20 i))) U)) q60 :); (Plot.app q31 q62 :) :); have q64 := (@plot_fun q6 (fun i => NSA.Obj.El q1) (fun i x =>
        Scale.R G) (internalSpace Dyn) q61 (fun i => instLawElInternalSpaceDyn q1) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => ravg fun z => Sub.dim (image (echo v num f (HEquiv.eval (A c (ieval num j) z) (q7 i))
        (HEquiv.eval (B c z) b)) U)) q63 :); (Plot.app q17 q64 :)
      have q66 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) q61 (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun b => ravg fun z => Sub.dim (image (echo v num f
        (HEquiv.eval (A c (ieval num j) z) i) (HEquiv.eval (B c z) b)) U)) q65
      have q67 := @instModMassMeasure q1 G (HDist.unif q1)
      have q68 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q3) (fun i => ravg fun b => ravg fun z => Sub.dim (image (echo v num f (HEquiv.eval (A c (ieval num j) z) i) (HEquiv.eval
        (B c z) b)) U)) q66
      have q69 := Sums.mul_left _ (Scale.res G (hnatCast (Clock.N c))) q68
      have q70 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q67 _ (@instSupportSupp q1 q3)
      have q71 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q5 q69 True.intro q0)); intro a
  (suffices q0 : ∀ (i : NSA.Obj.El (Clock.Time c)), @LE.le (Scale.R G) _ (Scale.res G (hnatCast (Clock.T c)) * Sub.dim (image (f j) U)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res G (hnatCast (Clock.N c))) (@ravg G
     (Clock.Time c) instHFiniteOfTestable _ (fun (z : NSA.Obj.El (Clock.Time c)) => @Sub.dim G kx C Z (@image G kx C X Z (@echo G kx C c X Z I _ v num f (@HEquiv.eval (Clock.Time c) (Clock.Time c) (A c (ieval num j) z) a) (@HEquiv.eval
     (Clock.Time c) (Clock.Time c) (B c z) i)) U)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q1 := Clock.Time c
      have q2 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ qi1)
      let q3 := HDist.measure (HDist.unif q1)
      have q4 := @HMeasure.slim_of_testable _ q3 (@Scale.Small.testable _ _ qi1)
      have q5 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q4) (Scale.res G (hnatCast (Clock.T c)) * Sub.dim (image (f j) U)) rfl
      have q30 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      have q47 := fun (q6 : Probe) (q7 : NSA.Obj.El q6.obj → NSA.Obj.El q1) (q8 : Plot q7) => have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q1 q6 :); have q11 := (fun (q10 : NSA.Obj.El q6.obj) =>
        @Scale.Small.testable _ _ qi1 :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q6) q9) q11 (plot_proof q11) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q6.obj) => q2) (plot_proof (fun
        (q13 : NSA.Obj.El q6.obj) => q2)) :); have q16 := (plot_proof (fun (q15 : NSA.Obj.El q6.obj) => qi2) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun (q15 : NSA.Obj.El q6.obj) => qi2) q16 :); have q45 := (fun (q18 : Probe)
        (q19 : NSA.Obj.El (Arr q18.obj q6.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El q1) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) Z q18 :); have q23 := (@legal_auto _ _ _
        (@Obj.instAllLegal G kx C) X q18 :); have q24 := (Plot.app (Plot.app (@legal_image G kx C q18) q23) q22 :); have q25 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr I (fixed ℕ))) num q18 :); have q26 := (Plot.app
        (@legal_echo _ kx C c X Z _ qi3 v q18) q25 :); have q29 := (fun (q27 : NSA.Obj.El q18.obj) => @HEquiv.eval._proof_1 q1 q1 (A c (ieval num j) (q20 q27)) a :); have q31 := (@legal_auto _ _ _ q30 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q1) q1) q18 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (fixed ℕ)) (ieval num j) q18 :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q31 (Plot.app (Plot.app (@legal_A G c q18) q32) q21) :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q33 (@legal_auto _ _ _
        (NSA.instAllLegalEl q1) a q18) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q26 (lf q18)) (fun i => HEquiv.eval (A c (ieval num j) (q20 i)) a) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q34) :); have q38 := (fun
        (q36 : NSA.Obj.El q18.obj) => @HEquiv.eval._proof_1 q1 q1 (B c (q20 q36)) (q7 (ieval q19 q36)) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q31 (Plot.app (@legal_B G c q18) q21) :); have q40 := (Plot.app
        (@legal_ieval_const q18.obj q6.obj q19 q18) (plot_id q18) :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q39 (Plot.app (Plot.asLegal q8 q18) q40) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ q35 (fun i => HEquiv.eval
        (B c (q20 i)) (q7 (ieval q19 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q41) :); have q43 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C X) U q18 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q18) q22) (Plot.app
        (Plot.app q24 q42) q43) :) :); have q46 := (@plot_fun q6 (fun i => NSA.Obj.El q1) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q1) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i z => Sub.dim (image (echo v num f (HEquiv.eval (A c (ieval num j) z) a) (HEquiv.eval (B c z) (q7 i))) U)) q45 :); (Plot.app q17 q46 :)
      have q48 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun z => Sub.dim
        (image (echo v num f (HEquiv.eval (A c (ieval num j) z) a) (HEquiv.eval (B c z) i)) U)) q47
      have q49 := @instModMassMeasure q1 G (HDist.unif q1)
      have q50 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q3) (fun i => ravg fun z => Sub.dim (image (echo v num f (HEquiv.eval (A c (ieval num j) z) a) (HEquiv.eval (B c z) i)) U)) q48
      have q51 := Sums.mul_left _ (Scale.res G (hnatCast (Clock.N c))) q50
      have q52 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q4 q49 _ (@instSupportSupp q1 q3)
      have q53 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q5 q51 True.intro q0)); intro b
  exact along u v num f U nj nn lf hl hu j a b

end OAI.NumberTheory.EllipticRank.SAM
