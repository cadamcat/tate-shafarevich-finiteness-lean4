-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Peer
public import OAI.NumberTheory.EllipticRank.Dense.Harp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Bench
open Classical

abbrev Axis (n : ℕˢ) := HFin (n^2+1)
abbrev Row (n : ℕˢ) := Axis n ×ᵢ Axis n ×ᵢ Axis n

variable {n : ℕˢ}

def step (i : Axis n) := (hval i : ℝˢ) / n

set_option maxHeartbeats 4000000 in
lemma round (hp : (0:ℝˢ) < n) (x : ℝˢ) (hx : 0 ≤ x) (h : x ≤ n) :
    (∃ i : Axis n, step i ≤ x ∧ x ≤ step i + (n:ℝˢ)⁻¹) ∧
    ∃ i : Axis n, x ≤ step i ∧ step i ≤ x + (n:ℝˢ)⁻¹ := by
  (suffices q0 : ∀ {n : Nat}, @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → ∀ (x : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0)
     (@Zero.toOfNat0 Real Real.instZero)) x → @LE.le Real Real.instLE x (@Nat.cast Real Real.instNatCast n) → And (∃ (i : Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat
     (@Monoid.toNPow Nat Nat.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))), And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real
     (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat
     (@Monoid.toNPow Nat Nat.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) i)) (@Nat.cast Real Real.instNatCast n)) x) (@LE.le Real Real.instLE x
     (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (@Fin.val (@HAdd.hAdd Nat Nat Nat
     (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1)
     (@One.toOfNat1 Nat Nat.instOne))) i)) (@Nat.cast Real Real.instNatCast n)) (@Inv.inv Real Real.instInv (@Nat.cast Real Real.instNatCast n))))) (∃ (i : Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat
     (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))), And (@LE.le Real Real.instLE x
     (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat
     (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) i)) (@Nat.cast Real Real.instNatCast n)))
     (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HPow.hPow Nat Nat Nat
     (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) n (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) i))
     (@Nat.cast Real Real.instNatCast n)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) x (@Inv.inv Real Real.instInv (@Nat.cast Real Real.instNatCast n))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q8 : (Hy ℝ) := hnatCast n
      let q27 := n ^ 2
      let q33 := q27 + 1
      let q56 := q8⁻¹
      have q104 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q102 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q6 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :); have q101 := (fun (q11 : Reidx q1)
        (q12 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q11.run i)))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ 0) :);
        have q99 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q11.stage x q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q13 q15 q14 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :);
        have q98 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), 0 ≤ q13 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q13 (q18.run i)) (@Transfer.Prog.models_empty q18.stage)
        (Rep.reidx q14 q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q11) q18) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run (q18.run i)))) q20 q22 :);
        have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q97 := (fun (q25 : Reidx q18.stage) (q26 : ∀ (i : ShelfModel.Sample), q13 (q18.run (q25.run i)) ≤ Nat.cast (q2 (q11.run (q18.run (q25.run i))))) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run (q18.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q25) :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => q2 (q11.run (q18.run (q25.run i))) ^ 2)
        (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q30 (@Transfer.tr_std q25.stage ℕ 1) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q27 1) _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q33 _ (fun i => q2 (q11.run (q18.run (q25.run i))) ^ 2 + 1) (@Transfer.Prog.models_empty q25.stage) q32 :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q63 := (fun (q36 : NSA.Obj.El (Axis n)) (q37 : Reidx q25.stage) (q38 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q18.run (q25.run
        (q37.run i)))) ^ 2 + 1)) (q39 : Rep q37.stage q36 q38) => have q40 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval q36)) q8 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i =>
        q2 (q11.run (q18.run (q25.run (q37.run i)))) ^ 2) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q25) q37))) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i =>
        1) q41 (@Transfer.tr_std q37.stage ℕ 1) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q27 1) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q33 _ (fun i => q2
        (q11.run (q18.run (q25.run (q37.run i)))) ^ 2 + 1) (@Transfer.Prog.models_empty q37.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q33) _ q36 _ q38 q44 q39 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q33 q36) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q36) _ (fun i => (q38 i).val) (@Transfer.Prog.models_empty q37.stage) q46 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval q36)) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (hval q36)) _ (fun i => Nat.cast (q38 i).val)
        (@Transfer.Prog.models_empty q37.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run (q18.run (q25.run (q37.run i)))))) q49 (@Transfer.Prog.rep_read _ _ _ _ _ q4
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q25) q37))) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (step q36) _ (fun i => Nat.cast (q38 i).val / Nat.cast (q2 (q11.run (q18.run (q25.run (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q50) :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q18) q25) q37 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q13 (q18.run (q25.run
        (q37.run i)))) q51 q52 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q13 (q18.run (q25.run (q37.run i))))
        (@Transfer.Prog.models_empty q37.stage) q52 :); have q57 := (@instAddHy._proof_1 ℝ Real.instAdd (step q36) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run (q18.run (q25.run
        (q37.run i)))))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q37.stage)
        (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q25) q37))) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q8) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q56 _ (fun i => (Nat.cast (q2 (q11.run (q18.run (q25.run (q37.run i))))))⁻¹) q51 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (step q36 + q56) _ (fun i => Nat.cast (q38 i).val / Nat.cast (q2 (q11.run
        (q18.run (q25.run (q37.run i))))) + (Nat.cast (q2 (q11.run (q18.run (q25.run (q37.run i))))))⁻¹) q55 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q60) :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q61 :);
        (Transfer.tr_and _ _ _ _ q54 q62 :) :); have q64 := (@Transfer.tr_ex q25.stage (Axis n) (fun i => Fin (q2 (q11.run (q18.run (q25.run i))) ^ 2 + 1)) (fun i => step i ≤ x ∧ x ≤ step i + q56) (fun i i_1 => Nat.cast i_1.val / Nat.cast
        (q2 (q11.run (q18.run (q25.run i)))) ≤ q13 (q18.run (q25.run i)) ∧ q13 (q18.run (q25.run i)) ≤ Nat.cast i_1.val / Nat.cast (q2 (q11.run (q18.run (q25.run i)))) + (Nat.cast (q2 (q11.run (q18.run (q25.run i)))))⁻¹) q35 q63 :);
        have q91 := (fun (q65 : NSA.Obj.El (Axis n)) (q66 : Reidx q25.stage) (q67 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q18.run (q25.run (q66.run i)))) ^ 2 + 1)) (q68 : Rep q66.stage q65 q67) => have q69 := (Rep.reidx (Rep.reidx
        (Rep.reidx q14 q18) q25) q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q13 (q18.run (q25.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q69 :);
        have q71 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (hval q65)) q8 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => q2 (q11.run (q18.run (q25.run (q66.run i)))) ^ 2)
        (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q66.stage)
        (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q25) q66))) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q72 (@Transfer.tr_std q66.stage ℕ 1) :);
        have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q27 1) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q33 _ (fun i => q2 (q11.run (q18.run (q25.run (q66.run i)))) ^ 2 + 1)
        (@Transfer.Prog.models_empty q66.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q33) _ q65 _ q67 q75 q68 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q33 q65) _ q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q65) _ (fun i => (q67 i).val) (@Transfer.Prog.models_empty q66.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hval q65)) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (hval q65)) _ (fun i => Nat.cast (q67 i).val) (@Transfer.Prog.models_empty q66.stage) q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run (q18.run (q25.run (q66.run i)))))) q80 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast n) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q18) q25) q66))) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (step q65) _ (fun i => Nat.cast (q67 i).val / Nat.cast (q2 (q11.run (q18.run (q25.run (q66.run i)))))) q70 (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q81) :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q8 _ (fun i => Nat.cast (q2 (q11.run (q18.run (q25.run (q66.run i)))))) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q11) q18) q25) q66))) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q8) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q56 _ (fun i => (Nat.cast (q2
        (q11.run (q18.run (q25.run (q66.run i))))))⁻¹) q70 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x q56) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (step q65) _
        (fun i => Nat.cast (q67 i).val / Nat.cast (q2 (q11.run (q18.run (q25.run (q66.run i)))))) (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q81) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (x + q56) _ (fun i => q13 (q18.run (q25.run (q66.run i))) + (Nat.cast (q2 (q11.run (q18.run (q25.run (q66.run i))))))⁻¹) q88 q87 :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q89 :);
        (Transfer.tr_and _ _ _ _ q83 q90 :) :); have q92 := (@Transfer.tr_ex q25.stage (Axis n) (fun i => Fin (q2 (q11.run (q18.run (q25.run i))) ^ 2 + 1)) (fun i => x ≤ step i ∧ step i ≤ x + q56) (fun i i_1 => q13 (q18.run
        (q25.run i)) ≤ Nat.cast i_1.val / Nat.cast (q2 (q11.run (q18.run (q25.run i)))) ∧ Nat.cast i_1.val / Nat.cast (q2 (q11.run (q18.run (q25.run i)))) ≤ q13 (q18.run (q25.run i)) + (Nat.cast (q2 (q11.run (q18.run
        (q25.run i)))))⁻¹) q35 q91 :); have q95 := (fun (q93 : ShelfModel.Sample) => q0 (q12 (q18.run (q25.run q93))) _ (q19 (q25.run q93)) (q26 q93) :); have q96 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q64 q92) q95 :);
        (Transfer.doneBase q25.stage _ q96 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q97 :) :); (Transfer.dischargeProof _ _ _ hx _ q17 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℝ) q99 :) :);
        (Transfer.dischargeProof _ _ _ hp _ q10 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q102 :)
      exact Transfer.doneClose _ _ q104); clear n round hp x hx h; intro n hp x hx h)
  have hi : x*n ≤ (n:ℝ)^2 := by rw [sq]; gcongr
  have lo : 0 ≤ x*n := mul_nonneg hx hp.le
  constructor
  · have a := Nat.floor_le lo
    refine ⟨⟨_,Nat.lt_succ_of_le ?_⟩,(div_le_iff₀ hp).mpr a,?_⟩
    · exact_mod_cast a.trans hi
    rw [← one_div, ← add_div]
    exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
  · refine ⟨⟨_,Nat.lt_succ_of_le (Nat.ceil_le.mpr ?_)⟩,
      (le_div_iff₀ hp).mpr (Nat.le_ceil _), (div_le_iff₀ hp).mpr ?_⟩
    · push_cast; exact hi
    rw [add_mul,inv_mul_cancel₀ hp.ne']
    exact (Nat.ceil_lt_add_one lo).le

def shape (a b t : ℝˢ) : Slot :=
  @Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) (fun ρ => Stamp) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ) => @dite Stamp (@And (0 < (delta% (delta% (delta% ρ.1).1).2)) (@And
    ((delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2)) (@And (@LE.le ℝ _ (delta% (delta% ρ.1).2) (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 0))))) (delta% (delta% (delta% ρ.1).1).2))) (0 < (delta% ρ.2))))) _ (fun h => { a := (delta% (delta% (delta% ρ.1).1).2), b := (delta% (delta% ρ.1).2), pos := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact And.left hpb1))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ), 0 < (delta% (delta% (delta% ρ.1).1).2) ∧ (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) ≤ 2 * (delta% (delta% (delta% ρ.1).1).2) ∧ 0 < (delta% ρ.2) → 0 < (delta% (delta% (delta% ρ.1).1).2)) ρ h, lt := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact And.left (@And.right _ _ hpb1)))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ), 0 < (delta% (delta% (delta% ρ.1).1).2) ∧ (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) ≤ 2 * (delta% (delta% (delta% ρ.1).1).2) ∧ 0 < (delta% ρ.2) → (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2)) ρ h, t := (delta% ρ.2), t_pos := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact And.right (@And.right _ _ (@And.right _ _ hpb1))))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ), 0 < (delta% (delta% (delta% ρ.1).1).2) ∧ (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) ≤ 2 * (delta% (delta% (delta% ρ.1).1).2) ∧ 0 < (delta% ρ.2) → 0 < (delta% ρ.2)) ρ h, b_le := ((fun hpb0 hpb1 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact And.left (@And.right _ _ (@And.right _ _ hpb1))))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℝ), 0 < (delta% (delta% (delta% ρ.1).1).2) ∧ (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% ρ.1).2) ∧ (delta% (delta% ρ.1).2) ≤ 2 * (delta% (delta% (delta% ρ.1).1).2) ∧ 0 < (delta% ρ.2) → (delta% (delta% ρ.1).2) ≤ 2 * (delta% (delta% (delta% ρ.1).1).2)) ρ h }) (fun h => default)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) b) t) (fixed Stamp) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q15 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 b q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ q4 q8 q5 :); have q13 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 t q6) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q6 q9 q7 :); have q12 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
         if h : 0 < ρ.1.1.2 ∧ ρ.1.1.2 < ρ.1.2 ∧ ρ.1.2 ≤ 2 * ρ.1.1.2 ∧ 0 < ρ.2 then { a := ρ.1.1.2, b := ρ.1.2, pos := h.left, lt := h.right.left, t := ρ.2, t_pos := h.right.right.right, b_le := h.right.right.left } else default) _
         (fixed Stamp) _ q10 (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
       exact Transfer.doneClose _ _ q19))

/-- Slot mesh. -/
def chair (r : Row n) :=
  shape (step (ifst r)) (step (ifst (isnd r))) (step (isnd (isnd r)))

lemma shaped {a b t} (h : 0 < a ∧ a < b ∧ b ≤ 2*a ∧ 0 < t) :
    (shape a b t).a = a ∧ (shape a b t).b = b ∧ (shape a b t).t = t := by
  (suffices q0 : ∀ {a b t : ℝ}, OfNat.ofNat (nat_lit 0) < a ∧ a < b ∧ b ≤ Nat.cast (nat_lit 2) * a ∧ OfNat.ofNat (nat_lit 0) < t → (Stamp.toBand (if h : OfNat.ofNat (nat_lit 0) < a ∧ a < b ∧ b ≤ OfNat.ofNat (nat_lit 2) * a ∧ OfNat.ofNat
     (nat_lit 0) < t then { a := a, b := b, pos := (shape._proof_2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t) h : OfNat.ofNat (nat_lit 0) < (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.1.2), lt := (shape._proof_3 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t) h : LT.lt (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.1.2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.2), t := t, t_pos := (shape._proof_4 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t) h : OfNat.ofNat (nat_lit 0) < (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t).2), b_le := shape._proof_5 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t) h : Stamp } else default)).a = a ∧ (Stamp.toBand (if h : OfNat.ofNat (nat_lit 0) < a ∧ a < b ∧ b ≤ OfNat.ofNat (nat_lit 2) * a ∧ OfNat.ofNat
     (nat_lit 0) < t then { a := a, b := b, pos := (shape._proof_2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t) h : OfNat.ofNat (nat_lit 0) < (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.1.2), lt := (shape._proof_3 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t) h : LT.lt (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.1.2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.2), t := t, t_pos := (shape._proof_4 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t) h : OfNat.ofNat (nat_lit 0) < (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t).2), b_le := shape._proof_5 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t) h : Stamp } else default)).b = b ∧ Stamp.t (if h : OfNat.ofNat (nat_lit 0) < a ∧ a < b ∧ b ≤ OfNat.ofNat (nat_lit 2) * a ∧ OfNat.ofNat
     (nat_lit 0) < t then { a := a, b := b, pos := (shape._proof_2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t) h : OfNat.ofNat (nat_lit 0) < (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.1.2), lt := (shape._proof_3 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t) h : LT.lt (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.1.2 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                              ℝ) PUnit.unit a) b) t).1.2), t := t, t_pos := (shape._proof_4 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t) h : OfNat.ofNat (nat_lit 0) < (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t).2), b_le := shape._proof_5 (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun
                              (ρ : PUnit.{1}) => ℝ) PUnit.unit a) b) t) h : Stamp } else default) = t from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q25 := shape a b t
      have q43 := fun (q26 : ShelfModel.Stage) => have q41 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 a q27) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q39 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q26 b q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q29 q33 q30 :); have q37 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q26 t q31) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q31 q34 q32 :); have q36 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
        if h : 0 < ρ.1.1.2 ∧ ρ.1.1.2 < ρ.1.2 ∧ ρ.1.2 ≤ 2 * ρ.1.1.2 ∧ 0 < ρ.2 then { a := ρ.1.1.2, b := ρ.1.2, pos := h.left, lt := h.right.left, t := ρ.2, t_pos := h.right.right.right, b_le := h.right.right.left } else default) _
        (fixed Stamp) _ q35 (@Transfer.tr_std q26 Type Stamp) :); (Transfer.doneBase q26 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q26 Type ℝ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q41 :)
      have q68 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q66 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 a q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 q9 q3 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 a) _ (@Transfer.Prog.models_push q1 _ _ q4 _ a _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q64 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 b q5) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ b _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (2 * a) _ (fun i => Nat.cast 2 * q2 i) q12 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q5 q19 q6 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q62 := (fun (q7 : ShelfModel.Sample → ℝ)
        (q8 : Rep q1 t q7) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q7 q9 q8 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q22 := (Transfer.tr_and _ _ _ _ q21
        (Transfer.tr_and _ _ _ _ q16 q18) :); have q60 := (fun (q23 : Reidx q1) (q24 : ∀ (i : ShelfModel.Sample), 0 < q2 (q23.run i) ∧ q2 (q23.run i) < q5 (q23.run i) ∧ q5 (q23.run i) ≤ Nat.cast 2 * q2 (q23.run i) ∧ 0 < q7 (q23.run i)) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q5
        (q23.run i)) q44 (Rep.reidx q6 q23) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q7 (q23.run i)) q45 (Rep.reidx q8 q23) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q43) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q25 _ (fun i => if h : 0 < q2 (q23.run i) ∧ q2 (q23.run i) < q5 (q23.run i) ∧ q5 (q23.run i) ≤ 2 * q2
        (q23.run i) ∧ 0 < q7 (q23.run i) then { a := q2 (q23.run i), b := q5 (q23.run i), pos := h.left, lt := h.right.left, t := q7 (q23.run i), t_pos := h.right.right.right, b_le := h.right.right.left } else default)
        (@Transfer.Prog.models_empty q23.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q25) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q25) _ (fun
        (i : ShelfModel.Sample) => Stamp.toBand (if h : OfNat.ofNat (nat_lit 0) < q2 (q23.run i) ∧ q2 (q23.run i) < q5 (q23.run i) ∧ q5 (q23.run i) ≤ OfNat.ofNat (nat_lit 2) * q2 (q23.run i) ∧ OfNat.ofNat (nat_lit 0) < q7
        (q23.run i) then { a := q2 (q23.run i), b := q5 (q23.run i), pos := h.left, lt := h.right.left, t := q7 (q23.run i), t_pos := h.right.right.right, b_le := h.right.right.left } else default))
        (@Transfer.Prog.models_empty q23.stage) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q25)) _ q50 :); have q52 := (Transfer.tr_eq _ _ (Slot.a q25) _ _ _ q51 (Rep.reidx q3 q23) :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q25)) _ q50 :); have q54 := (Transfer.tr_eq _ _ (Slot.b q25) _ _ _ q53 (Rep.reidx q6 q23) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.t._proof_1 q25) _ q48 :); have q56 := (Transfer.tr_eq _ _ (Slot.t q25) _ _ _ q55 (Rep.reidx q8 q23) :); have q57 := (Transfer.tr_and _ _ _ _ q52 (Transfer.tr_and _ _ _ _ q54 q56) :); have q59 := (Transfer.finish _ _ q57 (fun
        (q58 : ShelfModel.Sample) => q0 (q24 q58)) :); (Transfer.doneBase q23.stage _ q59 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_and _ _ _ _ q11 q22) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q66 :)
      exact Transfer.doneClose _ _ q68); clear a b t h; intro a b t h); push_cast at h; rw [dif_pos h]; exact ⟨rfl,rfl,rfl⟩

lemma log (s : Slot) : s.ell = hlog s.b - hlog s.a := by
  (suffices q0 : ∀ (s : Stamp), Band.ell s.toBand = Real.log s.b - Real.log s.a from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @instSubHy._proof_1 ℝ Real.instSub (hlog (Slot.b s)) (hlog (Slot.a s))
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (Slot.b s) _ (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Slot.b s)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog
        (Slot.b s)) _ (fun i => Real.log (q2 i).b) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (Slot.a s) _ (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Slot.a s)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog
        (Slot.a s)) _ (fun i => Real.log (q2 i).a) q12 q15 :); have q17 := (Transfer.tr_eq _ _ (Slot.ell s) _ _ _ q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16) :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0
        (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q20 :)
      exact Transfer.doneClose _ _ q22); clear s; intro s); exact Real.log_div s.pos'.ne' s.pos.ne'

set_option maxHeartbeats 4000000 in
/-- Inner mesh approximation. -/
lemma inside (G : Scale) (g : 1 ≺ₐ[G.v] (n:ℝˢ)) {s : Slot} (hs : s.Mod G)
    (w : G.res s.mu ≠ 0) :
    ∃ r : Row n, chair r ≤ s ∧ G.res (chair r).mu = G.res s.mu := by
  have hp : (0:ℝˢ) < n := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (hnatCast n)
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (hnatCast n) (Tropic.Step.one q3)) (Iff.refl (¬Grow (Scale.v G) (hnatCast n) 1)) g
                              have q8 := fun (q5 : Tropic.Good q3 true true (hnatCast n)) => have q6 := (Tropic.Step.sign_zero q3 (hnatCast n) (trop_hnatCast n) q5 :); (Tropic.Step.cmp_z _ _ _ _ q7 q6 :)
                              have q9 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast n)) (¬Tropic.Good q3 true true (hnatCast n)) q4 q8
                              have q10 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast n))) => q1 q9
                              exact byContradiction q10)
  obtain ⟨i,ia,ib⟩ := (round hp s.a s.a_pos.le (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast n
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := HB.a (Slot.I s)
                                                    let q7 := Tropic.Step.zero q5
                                                    have q8 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
                                                    have q9 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
                                                    have q12 := fun (q3 : Tropic.Good q5 false false q6) => have q10 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q9 q3) :);
                                                      (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (HB.a_pos (Slot.I s)) (Iff.mp q8 q10) :)
                                                    let q13 := Tropic.Step.one q5
                                                    have q14 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q13 (@And.left _ _ hs) q12
                                                    let q16 := Tropic.Op.sub q5 q6 q2
                                                    let q17 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q2) (Tropic.fork q5 2 (fun h => q6) fun h => q16) }
                                                    have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 3 q16 7 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q17 2 q6 7 rfl rfl)
                                                      (Tropic.Op.subRow q5 q6 q2)
                                                    have q19 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                    have q30 := fun (q28 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q7 q2) hp (Tropic.Step.of_zero q5 q2 true q28)
                                                    have q32 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 q13 7 rfl rfl) (@And.left _ _ hs) q12 (Tropic.Mag.rootMark q5 (Scale.v G))
                                                    have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q2 q13) (Iff.refl (¬Grow (Scale.v G) q2 1)) g
                                                    have q34 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                    have q36 := fun (q1 : ¬Slot.a s ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false q16) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q2) (@Tropic.Step.sign_cover q5 q16 q21)) :);
                                                      have q24 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q17 3 q16 7 rfl rfl) (byContradiction q23) :); have q27 := (fun (q15 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) =>
                                                      have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 2 q6 7 rfl rfl) q15 :); have q25 := (Tropic.Lin.plus q5 q17 true q2 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 2))) q20 (Tropic.Pack.spot (Nat.pow 7 3)) q24 :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl)
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q25) 0
                                                      (@Tropic.checked q5 q17 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q7 q2) hp) :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q2 7 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q17 2 q6 7 rfl rfl) (byContradiction q27) q30 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q5 q17 0 q13 7 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q2 7 rfl rfl) q33 q14 _ (Tropic.Mag.plus _ _ _ _ q32 _ q31) q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                    exact byContradiction q36))).2
  obtain ⟨j,ja,jb⟩ := (round hp s.b s.b_pos.le (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast n
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := HB.a (Slot.I s)
                                                    let q7 := Tropic.Step.zero q5
                                                    have q8 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
                                                    have q9 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
                                                    have q12 := fun (q3 : Tropic.Good q5 false false q6) => have q10 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q9 q3) :);
                                                      (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (HB.a_pos (Slot.I s)) (Iff.mp q8 q10) :)
                                                    let q13 := Tropic.Step.one q5
                                                    have q14 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q13 (@And.left _ _ hs) q12
                                                    have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q17 := 2 * Slot.a s
                                                    have q18 := Tropic.Op.scaleMul q5 2 q6 q17 1 2 rfl (Tropic.Op.castRow q5 2)
                                                    let q19 := Tropic.Op.sub q5 (HB.b (Slot.I s)) q2
                                                    let q20 := Tropic.Op.sub q5 (HB.b (Slot.I s)) q17
                                                    let q21 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q2) fun h => q6)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                      (fun h => q19) fun h => HB.b (Slot.I s)) (Tropic.fork q5 5 (fun h => q17) fun h => q20)) }
                                                    have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q21 5 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q6 15 rfl rfl) _ _ q18
                                                    have q23 := Tropic.spot_intro q5 q21 4 (HB.b (Slot.I s)) 15 rfl rfl
                                                    have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 6 q20 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q17 15 rfl rfl) _ _ q23 (Tropic.Op.subRow q5 (HB.b (Slot.I s)) q17)
                                                    have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q24
                                                    have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) _ _
                                                      (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q25
                                                    have q34 := @Iff.mp _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 (HB.b (Slot.I s)) q17) (Params.b_le s)
                                                    have q35 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q21 6 q20 15 rfl rfl) q34
                                                    have q40 := Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl false false
                                                    have q44 := fun (q39 : Tropic.Good q5 false false q2) => have q41 := (Tropic.Step.of_zero q5 (q2⁻¹) true (Iff.mpr q40 q39) :); have q42 := (Iff.mp (Tropic.Step.inv_good q5 q2
                                                      (q2⁻¹) rfl true true) q41 :); (@Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q7 q2) hp q42 :)
                                                    have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) (@And.left _ _ hs) q12 (Tropic.Mag.rootMark q5
                                                      (Scale.v G))
                                                    have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q2 q13) (Iff.refl (¬Grow (Scale.v G) q2 1)) g
                                                    have q48 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                                                    have q50 := fun (q1 : ¬Slot.b s ≤ q2) => have q29 := (fun (q27 : ¬Tropic.Good q5 true false q19) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q19 q27)) :);
                                                      have q30 := (Tropic.Lin.ofGood q5 q21 true q2 false q19 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q21 3 q19 15 rfl rfl) (byContradiction q29) :);
                                                      have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q26) (Tropic.Pack.spot (Nat.pow 15 3)) q30 :); have q38 := (fun (q15 : ¬Tropic.Cmp q5
                                                      (Tropic.Step.two q5) q2 q6) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 2 q6 15 rfl rfl) q15 :); have q33 := (Tropic.Lin.times q5 q21 true q2
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q32 2 :); have q36 := (Tropic.Lin.plus q5 q21 true q2 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2) q33
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q35 :); (Tropic.Lin.finish q5 q21 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl)
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1) (Tropic.Pack.swap
                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q36) 0 (@Tropic.checked q5 q21 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q7 q2) hp) :) :);
                                                      have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q6 15 rfl rfl) (byContradiction q38) q44 (Tropic.Mag.twoMark q5
                                                      (Scale.v G)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q2 15 rfl rfl) q47 q14 _
                                                      (Tropic.Mag.plus _ _ _ _ q46 _ q45) q48 :); (Tropic.Mag.finish _ _ q49 :)
                                                    exact byContradiction q50))).1
  obtain ⟨k,ka,kb⟩ := (round hp s.t s.t_pos.le (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast n
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := HB.a (Slot.I s)
                                                    let q7 := Tropic.Step.zero q5
                                                    have q8 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
                                                    have q9 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
                                                    have q12 := fun (q3 : Tropic.Good q5 false false q6) => have q10 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q9 q3) :);
                                                      (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (HB.a_pos (Slot.I s)) (Iff.mp q8 q10) :)
                                                    let q13 := Tropic.Step.one q5
                                                    have q14 := Tropic.Step.cmp_link q5 (Scale.v G) q6 q13 (@And.left _ _ hs) q12
                                                    have q17 := fun (q15 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q7 (Slot.t s)) (Slot.t_pos s)
                                                      (Tropic.Step.of_zero q5 (Slot.t s) true q15)
                                                    let q18 := Tropic.Op.sub q5 (Slot.t s) q2
                                                    let q19 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q2) (Tropic.fork q5 2 (fun h => Slot.t s) fun h => q18) }
                                                    have q20 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 2 (Slot.t s) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q13 7 rfl rfl) (And.right (@And.right _ _ hs)) q17
                                                      (Tropic.Mag.rootMark q5 (Scale.v G))
                                                    have q22 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 3 q18 7 rfl rfl) q2 _
                                                      (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 (Slot.t s) 7 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                                    have q32 := Tropic.Step.inv_good q5 q2 (q2⁻¹) rfl false false
                                                    have q36 := fun (q31 : Tropic.Good q5 false false q2) => have q33 := (Tropic.Step.of_zero q5 (q2⁻¹) true (Iff.mpr q32 q31) :); have q34 := (Iff.mp (Tropic.Step.inv_good q5 q2
                                                      (q2⁻¹) rfl true true) q33 :); (@Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q7 q2) hp q34 :)
                                                    have q38 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q2 q13) (Iff.refl (¬Grow (Scale.v G) q2 1)) g
                                                    have q39 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                    have q41 := fun (q1 : ¬Slot.t s ≤ q2) => have q26 := (fun (q24 : ¬Tropic.Good q5 true false q18) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q18 q24)) :);
                                                      have q27 := (Tropic.Lin.ofGood q5 q19 true q2 false q18 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q19 3 q18 7 rfl rfl) (byContradiction q26) :); have q30 := (fun
                                                      (q21 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (Slot.t s)) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 2 (Slot.t s) 7 rfl rfl) q21 :);
                                                      have q28 := (Tropic.Lin.plus q5 q19 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q23 (Tropic.Pack.spot (Nat.pow 7 3)) q27 :); (Tropic.Lin.finish q5 q19 true q2 true
                                                      (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                      (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                                      (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q28) 0 (@Tropic.checked q5 q19 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q7 q2) hp) :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 (Slot.t s) 7 rfl rfl) (byContradiction q30) q36 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                      have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q13 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q2 7 rfl rfl) q38 q14 _
                                                      (Tropic.Mag.plus _ _ _ _ q20 _ q37) q39 :); (Tropic.Mag.finish _ _ q40 :)
                                                    exact byContradiction q41))).1

  refine ⟨ipair i (ipair j k),?_⟩
  simp only [chair,ifst_ipair,isnd_ipair]
  let t := shape (step i) (step j) (step k)
  change t ≤ s ∧ G.res t.mu = _
  have q : s.ell * s.a ≤ s.b - s.a := by
    -- as Rebase Peer
    (suffices q0 : ∀ {s : Stamp}, Band.ell s.toBand * s.a ≤ s.b - s.a from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @instMulHy._proof_1 ℝ Real.instMul (Slot.ell s) (Slot.a s)
        have q13 := @instSubHy._proof_1 ℝ Real.instSub (Slot.b s) (Slot.a s)
        have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 i).toBand)
          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell s) _ (fun i => Band.ell
          (q2 i).toBand) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i =>
          (q2 i).a) q9 q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell s * Slot.a s) _ (fun i => Band.ell (q2 i).toBand * (q2 i).a) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q11) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _ (fun i => (q2 i).b)
          (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i => (q2 i).a) q15 q10 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (Slot.b s - Slot.a s) _ (fun i => (q2 i).b - (q2 i).a) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (Transfer.finish _ _ q18 (fun
          (q19 : ShelfModel.Sample) => @q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q21 :)
        exact Transfer.doneClose _ _ q23); clear s hs w ia ib ja jb ka kb; intro s)
    rw [← le_div_iff₀ s.pos, sub_div,div_self s.pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
  obtain ⟨ta,tb,tt⟩ : t.a = step i ∧ t.b = step j ∧ t.t = step k := shaped
    ⟨s.a_pos.trans_le ia,by (set_option backward.isDefEq.respectTransparency false in
                             let qq2 := step i
                             let qq3 := step j
                             have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                             let qq7 := Tropic.Step.one qq6
                             let qq9 := Scale.R.val (Scale.res G (Slot.mu s))
                             have qq11 := fun (qq8 : Tropic.Good qq6 false false qq9) => Iff.mp (Iff.refl (¬Scale.res G (Slot.mu s) = 0)) w (@Iff.mpr _ _ (@RTrop.eq G _ _) qq8)
                             have qq12 := Tropic.Step.cmp_link qq6 (Scale.v G) qq9 qq7 (@Scale.R.mod G (Scale.res G (Slot.mu s))) qq11
                             let qq14 := HB.a (Slot.I s)
                             let qq15 := Tropic.Step.zero qq6
                             let qq16 := (Slot.a s)⁻¹
                             have qq17 := Tropic.Step.inv_good qq6 qq14 qq16 rfl false false
                             have qq21 := fun (qq13 : Tropic.Good qq6 false false qq14) => have qq18 := (Tropic.Step.of_zero qq6 qq16 true (Iff.mpr qq17 qq13) :); have qq19 := (Iff.mp
                               (Tropic.Step.inv_good qq6 qq14 qq16 rfl true true) qq18 :); (@Iff.mp (0 < qq14) (¬Tropic.Good qq6 true true qq14) (Tropic.Op.ltNot qq6 qq15 qq14) (HB.a_pos (Slot.I s)) qq19 :)
                             let qq22 := Slot.mu s - qq9
                             let qq23 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq9 (@Scale.R.val G 0)
                             let qq24 : (Hy ℝ) := hnatCast n
                             let qq25 := qq24⁻¹
                             let qq26 := HB.ell (Slot.I s)
                             let qq27 := Slot.ell s * Slot.a s
                             let qq28 := Slot.b s - Slot.a s
                             let qq29 := Tropic.Op.sub qq6 qq3 qq2
                             let qq30 := Tropic.Op.sub qq6 qq2 (Slot.a s + qq25)
                             let qq31 := qq3 + qq25
                             let qq32 := Tropic.Op.sub qq6 (HB.b (Slot.I s)) qq31
                             let qq33 := Tropic.Op.sub qq6 qq27 qq28
                             let qq34 : (Tropic.Basis qq6) := { base := 25, env := Tropic.fork qq6 10 (Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq22) fun h => qq7) (Tropic.fork qq6 2 (fun h => qq23)
                                                                  (Tropic.fork qq6 3 (fun h => qq24) fun h => qq14))) (Tropic.fork qq6 7 (Tropic.fork qq6 5 (fun h => qq16) (Tropic.fork qq6 6 (fun h => Slot.t s) fun h => qq25))
                                                                  (Tropic.fork qq6 8 (fun h => qq26) (Tropic.fork qq6 9 (fun h => qq27) fun h => Slot.t s * Slot.ell s)))) (Tropic.fork qq6 16 (Tropic.fork qq6 13 (Tropic.fork qq6 11 (fun h =>
                               qq28) (Tropic.fork qq6 12 (fun h => qq29) fun h => qq2)) (Tropic.fork qq6 14 (fun h => qq3) (Tropic.fork qq6 15 (fun h => Slot.a s + qq25) fun h => qq30))) (Tropic.fork qq6 19 (Tropic.fork qq6 17 (fun h =>
                               qq31) (Tropic.fork qq6 18 (fun h => qq32) fun h => HB.b (Slot.I s))) (Tropic.fork qq6 20 (fun h => qq33) (Tropic.fork qq6 21 (fun h => qq15) fun h => qq9)))) }
                             have qq35 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq34 4 qq14 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 5 qq16 25 rfl rfl) (@Eq.refl (Hy ℝ) qq16) qq21
                             have qq38 := fun (qq36 : Tropic.Good qq6 false false qq16) => @Iff.mp (0 < qq14) (¬Tropic.Good qq6 true true qq14) (Tropic.Op.ltNot qq6 qq15 qq14) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                               (Tropic.Step.inv_good qq6 qq14 qq16 rfl true true) (@Tropic.Step.of_zero qq6 qq16 _ qq36))
                             have qq39 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq34 5 qq16 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 1 qq7 25 rfl rfl) (And.left (@And.right _ _ hs)) qq38 (Tropic.Mag.rootMark qq6 (Scale.v G))
                             have qq40 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq35
                             have qq41 := Tropic.spot_intro qq6 qq34 6 (Slot.t s) 25 rfl rfl
                             have qq44 := fun (qq42 : Tropic.Good qq6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq6
                               (Slot.t s) true qq42)
                             have qq45 := Tropic.Mag.weak _ _ _ _ _ _ qq41 _ _ (Tropic.spot_intro qq6 qq34 1 qq7 25 rfl rfl) (And.right (@And.right _ _ hs)) qq44 (Tropic.Mag.rootMark qq6 (Scale.v G))
                             have qq47 := Tropic.Step.inv_good qq6 qq24 qq25 rfl false false
                             have qq51 := fun (qq46 : Tropic.Good qq6 false false qq24) => have qq48 := (Tropic.Step.of_zero qq6 qq25 true (Iff.mpr qq47 qq46) :); have qq49 := (Iff.mp
                               (Tropic.Step.inv_good qq6 qq24 qq25 rfl true true) qq48 :); (@Iff.mp (0 < qq24) (¬Tropic.Good qq6 true true qq24) (Tropic.Op.ltNot qq6 qq15 qq24) hp qq49 :)
                             have qq52 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq34 3 qq24 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 7 qq25 25 rfl rfl) rfl qq51
                             have qq53 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq52)
                             have qq54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq39) _ (Tropic.Mag.plus _ _ _ _ qq45 _ qq53)
                             have qq57 := fun (qq55 : Tropic.Good qq6 false false qq26) => @Iff.mp (0 < qq26) (¬Tropic.Good qq6 true true qq26) (Tropic.Op.ltNot qq6 qq15 qq26) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq6 qq26 true qq55)
                             have qq58 := Tropic.Step.prod_nz qq6 qq26 qq14 qq27 rfl qq57 qq21
                             have qq59 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq6 qq34 8 qq26 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 4 qq14 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 9 qq27 25 rfl rfl) rfl qq58
                             have qq60 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq59)
                             have qq61 := Tropic.Mag.plus _ _ _ _ qq60 _ (@Tropic.Mag.ofUnit qq6 qq34 _ _ (@Tropic.Mag.ofMul qq6 qq34 _ _ qq41 qq26 _ (Tropic.spot_intro qq6 qq34 8 qq26 25 rfl rfl) _ _
                               (@Tropic.spot_intro qq6 qq34 10 _ 25 rfl rfl) rfl (@Tropic.Step.prod_nz qq6 _ qq26 _ rfl qq44 qq57)))
                             have qq62 := Tropic.spot_intro qq6 qq34 10 (Slot.t s * Slot.ell s) 25 rfl rfl
                             let qq65 := Tropic.Step.two qq6
                             have qq66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq34 12 qq29 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 13 qq2 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 14 qq3 25 rfl rfl)
                               (Tropic.Op.subRow qq6 qq3 qq2)
                             have qq67 := Tropic.Lin.rzPlus _ _ _ qq66 _ (@Tropic.Lin.rzPlus qq6 qq34 _ (@Tropic.Lin.radd qq6 qq34 qq14 _ (Tropic.spot_intro qq6 qq34 4 qq14 25 rfl rfl) qq25 _
                               (Tropic.spot_intro qq6 qq34 7 qq25 25 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq34 15 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd qq6 qq34 qq30 _ (@Tropic.spot_intro qq6 qq34 16 qq30 25 rfl rfl) _ _
                               (@Tropic.spot_intro qq6 qq34 15 _ 25 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq34 13 qq2 25 rfl rfl) (@Tropic.Op.subRow qq6 qq2 _)))
                             have qq68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq34 14 qq3 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 7 qq25 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 17 qq31 25 rfl rfl) rfl
                             have qq69 := Tropic.spot_intro qq6 qq34 19 (HB.b (Slot.I s)) 25 rfl rfl
                             have qq70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq34 18 qq32 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 17 qq31 25 rfl rfl) _ _ qq69 (Tropic.Op.subRow qq6 (HB.b (Slot.I s)) qq31)
                             have qq71 := Tropic.Lin.rzPlus _ _ _ qq70 _ (@Tropic.Lin.rzNeg qq6 qq34 _ (@Tropic.Lin.radd qq6 qq34 qq28 _ (Tropic.spot_intro qq6 qq34 11 qq28 25 rfl rfl) qq14 _
                               (Tropic.spot_intro qq6 qq34 4 qq14 25 rfl rfl) _ _ qq69 (@Tropic.Op.subRow qq6 _ qq14)))
                             have qq72 := Tropic.Lin.rzPlus _ _ _ qq67 _ (Tropic.Lin.rzPlus _ _ _ qq68 _ qq71)
                             have qq80 := @Iff.mp _ (Tropic.Good qq6 true true qq30) (Tropic.Op.leSub qq6 qq2 (Slot.a s + qq25)) ib
                             have qq81 := Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq6 qq34 16 qq30 25 rfl rfl) qq80
                             have qq82 := @Iff.mp _ (Tropic.Good qq6 true true qq32) (Tropic.Op.leSub qq6 (HB.b (Slot.I s)) qq31) jb
                             have qq83 := Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq6 qq34 18 qq32 25 rfl rfl) qq82
                             have qq84 := Tropic.Lin.plus qq6 qq34 true qq28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) qq81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) qq83
                             have qq88 := fun (qq86 : Tropic.Good qq6 true true qq28) => Iff.mp (Tropic.Op.ltNot qq6 qq14 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 _ qq14) qq86)
                             have qq94 := fun (qq91 : Tropic.Good qq6 false false qq28) => have qq92 := (@Iff.mpr _ (Tropic.Good qq6 true true qq28) (Tropic.Op.leSub qq6 (HB.b (Slot.I s)) qq14) (Tropic.Step.of_zero qq6 qq28 true qq91) :);
                               (Iff.mp (Tropic.Op.ltNot qq6 qq14 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) qq92 :)
                             have qq98 := @Iff.mp _ (Tropic.Good qq6 true true qq33) (Tropic.Op.leSub qq6 qq27 qq28) q
                             have qq99 := Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (Tropic.spot_intro qq6 qq34 20 qq33 25 rfl rfl) qq98
                             have qq105 := fun (qq103 : ¬Tropic.Good qq6 true false qq26) => @Iff.mp (0 < qq26) (¬Tropic.Good qq6 true true qq26) (Tropic.Op.ltNot qq6 qq15 qq26) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ qq103)
                             have qq106 := Tropic.Step.inv_good qq6 qq14 qq16 rfl true false
                             have qq109 := fun (qq107 : ¬Tropic.Good qq6 true false qq16) => @Iff.mp (0 < qq14) (¬Tropic.Good qq6 true true qq14) (Tropic.Op.ltNot qq6 qq15 qq14) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                               (Tropic.Step.inv_good qq6 qq14 qq16 rfl true true) (@Tropic.Step.sign_cover qq6 qq16 qq107))
                             have qq110 := Tropic.Step.prod_sign qq6 qq26 qq14 qq27 rfl false false (byContradiction qq105) (Iff.mp qq106 (byContradiction qq109))
                             have qq112 := fun (qq102 : Tropic.Good qq6 true true qq27) => Tropic.Step.prod_nz qq6 qq26 qq14 qq27 rfl qq57 qq21 (Tropic.Step.sign_zero _ _ qq110 qq102)
                             have qq114 := fun (qq96 : ¬Tropic.Cmp qq6 qq65 qq27 qq28) => have qq97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq34 11 qq28 25 rfl rfl) qq96 :);
                               have qq100 := (Tropic.Lin.plus qq6 qq34 true qq27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) qq97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) qq99 :);
                               have qq101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq34 _ qq27 _ (@Tropic.Lin.radd qq6 qq34 qq33 _ (@Tropic.spot_intro qq6 qq34 20 qq33 25 rfl rfl) qq28 _
                               (Tropic.spot_intro qq6 qq34 11 qq28 25 rfl rfl) qq27 _ (Tropic.spot_intro qq6 qq34 9 qq27 25 rfl rfl) (@Tropic.Op.subRow qq6 qq27 qq28))) _ qq100 :);
                               (Tropic.Lin.finish qq6 qq34 true qq27 true (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro qq6 qq34 9 qq27 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 25 20)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 25 20))))) qq101 0 (@Tropic.checked qq6 qq34 _ 25 rfl rfl) qq112 :)
                             have qq115 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq34 9 qq27 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 11 qq28 25 rfl rfl) (byContradiction qq114) qq58 (Tropic.Mag.twoMark qq6 (Scale.v G))
                             have qq118 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq24 qq7) (Iff.refl (¬Grow (Scale.v G) qq24 1)) g
                             have qq119 := Tropic.checked qq6 qq34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                               (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 25 9))))))))) 25 rfl rfl
                             have qq125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq34 _ (@Tropic.Lin.radd qq6 qq34 qq23 _ (Tropic.spot_intro qq6 qq34 2 qq23 25 rfl rfl) qq15 _ (@Tropic.spot_intro qq6 qq34 21 qq15 25 rfl rfl) qq9 _
                               (@Tropic.spot_intro qq6 qq34 22 qq9 25 rfl rfl) (@Tropic.Op.subRow qq6 qq9 qq15))) _ (@Tropic.Lin.rzNeg qq6 qq34 _ (@Tropic.Lin.radd qq6 qq34 qq22 _ (@Tropic.spot_intro qq6 qq34 0 qq22 25 rfl rfl) qq9 _
                               (@Tropic.spot_intro qq6 qq34 22 qq9 25 rfl rfl) _ _ qq62 (@Tropic.Op.subRow qq6 _ qq9)))
                             have qq126 := Tropic.Lin.ofGood _ _ false qq23 false _ _ (Tropic.spot_intro qq6 qq34 21 qq15 25 rfl rfl) rfl
                             have qq127 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq23 _ qq125) (Tropic.Pack.spot (Nat.pow 25 21)) qq126
                             have qq131 := fun (qq129 : ¬Tropic.Cmp qq6 (Scale.v G) qq7 qq23) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq23) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) qq11))
                               (@Iff.mpr _ _ (@Iff.refl _) qq129)
                             have qq132 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq34 1 qq7 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 2 qq23 25 rfl rfl) (byContradiction qq131) qq12 (Tropic.Mag.rootMark qq6 (Scale.v G))
                             have qq133 := Tropic.Mag.plus _ _ _ _ qq45 _ (Tropic.Mag.plus _ _ _ _ qq132 _ qq53)
                             have qq134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq39) _ qq133
                             have qq142 := Tropic.Step.cmp_link _ _ _ _ (byContradiction qq131) qq12
                             have qq147 := fun (qq1 : ¬qq2 < qq3) => have qq74 := (fun (qq73 : ¬Tropic.Op.le qq6 qq3 qq2) => qq1 (Iff.mpr (Tropic.Op.ltNot qq6 qq2 qq3) qq73) :); have qq75 := (@Iff.mp _ (Tropic.Good qq6 true true qq29)
                               (Tropic.Op.leSub qq6 qq3 qq2) (byContradiction qq74) :); have qq76 := (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ (Tropic.spot_intro qq6 qq34 12 qq29 25 rfl rfl) qq75 :); have qq77 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ true qq28 _ qq72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) qq76 :); have qq90 := (fun (qq64 : ¬Tropic.Cmp qq6 qq65 qq28 qq25) =>
                               have qq78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq34 7 qq25 25 rfl rfl) qq64 :); have qq79 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 25 7))) qq78 2 :); have qq85 := (Tropic.Lin.plus _ _ _ _ _ qq77 _ (Tropic.Lin.plus _ _ _ _ _ qq79 _ qq84) :); (Tropic.Lin.finish qq6 qq34 true qq28 true (Tropic.Pack.spot (Nat.pow 25 11))
                               (Tropic.spot_intro qq6 qq34 11 qq28 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot
                               (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 7)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 25 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 25 12)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 25 18)))))) qq85 0 (@Tropic.checked qq6 qq34 _ 25 rfl rfl) qq88 :) :); have qq95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq34 11 qq28 25 rfl rfl) _ _
                               (Tropic.spot_intro qq6 qq34 7 qq25 25 rfl rfl) (byContradiction qq90) qq94 (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq121 := (fun (qq4 : ¬Tropic.Cmp qq6 (Scale.v G) (Slot.t s * Slot.ell s) qq7) =>
                               have qq63 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq6 qq34 1 qq7 25 rfl rfl) _ _ qq62 qq4 qq12 :); have qq116 := (Tropic.Mag.plus _ _ _ _ qq63 _
                               (Tropic.Mag.plus _ _ _ _ qq95 _ qq115) :); have qq117 := (Tropic.Mag.plus _ _ _ _ qq54 _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq116) :); have qq120 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro qq6 qq34 1 qq7 25 rfl rfl) _ _ (Tropic.spot_intro qq6 qq34 3 qq24 25 rfl rfl) qq118 qq12 _ qq117 qq119 :); (Tropic.Mag.finish _ _ qq120 :) :); have qq122 := (Tropic.Op.impApp _ _
                               (@Scale.res_approx G (Slot.mu s)) (byContradiction qq121) :); have qq123 := (@Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq7 qq22) (@Iff.refl _) qq122 :); have qq138 := (fun (qq128 : Tropic.Cmp qq6 qq65 qq23
                               (Slot.t s * Slot.ell s)) => have qq135 := (Tropic.Mag.plus _ _ _ _ qq95 _ (@Tropic.Mag.plus qq6 qq34 _ _ qq115 _ (@Tropic.Mag.weak qq6 qq34 _ qq65 qq23 _
                               (Tropic.spot_intro qq6 qq34 2 qq23 25 rfl rfl) _ _ qq62 qq128 (@Tropic.Step.cmp_link qq6 _ qq7 qq23 (byContradiction qq131) qq12) (Tropic.Mag.twoMark qq6 (Scale.v G)))) :);
                               have qq136 := (Tropic.Mag.plus _ _ _ _ qq134 _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq135) :); have qq137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq34 1 qq7 25 rfl rfl) _ _
                               (Tropic.spot_intro qq6 qq34 3 qq24 25 rfl rfl) qq118 qq12 _ qq136 (@Tropic.checked qq6 qq34 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ qq137 :) :);
                               have qq139 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq62 qq138 :); have qq144 := (fun (qq124 : ¬Tropic.Cmp qq6 qq65 qq23 qq22) => have qq140 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro qq6 qq34 0 qq22 25 rfl rfl) qq124 :); have qq141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) qq139 (Tropic.Pack.spot (Nat.pow 25 0)) qq140 :);
                               (Tropic.Lin.finish qq6 qq34 false qq23 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro qq6 qq34 2 qq23 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))) (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Lin.plus _ _ _ _ _ qq127 _ qq141) 0 (@Tropic.checked qq6 qq34 _ 25 rfl rfl) qq142 :) :);
                               have qq145 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq144) qq142 :); have qq146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) qq123 qq145 _ (@Tropic.Mag.plus qq6 qq34 _ _ qq132 _ (@Tropic.Mag.weak qq6 qq34 _ qq65 qq23 _ (Tropic.spot_intro qq6 qq34 2 qq23 25 rfl rfl) qq22 _
                               (Tropic.spot_intro qq6 qq34 0 qq22 25 rfl rfl) (byContradiction qq144) qq142 (Tropic.Mag.twoMark qq6 (Scale.v G)))) (@Tropic.checked qq6 qq34 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ qq146 :)
                             exact byContradiction qq147),ja.trans (s.b_le.trans (mul_le_mul_of_nonneg_left ia zero_le_two)),
      by (set_option backward.isDefEq.respectTransparency false in
          have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
          let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
          let qq5 := Tropic.Step.one qq4
          let qq7 := Scale.R.val (Scale.res G (Slot.mu s))
          have qq9 := fun (qq6 : Tropic.Good qq4 false false qq7) => Iff.mp (Iff.refl (¬Scale.res G (Slot.mu s) = 0)) w (@Iff.mpr _ _ (@RTrop.eq G _ _) qq6)
          have qq10 := Tropic.Step.cmp_link qq4 (Scale.v G) qq7 qq5 (@Scale.R.mod G (Scale.res G (Slot.mu s))) qq9
          let qq12 : (Hy ℝ) := hnatCast n
          let qq13 := Tropic.Step.zero qq4
          have qq14 := Tropic.Step.inv_good qq4 qq12 (qq12⁻¹) rfl true true
          have qq15 := Tropic.Step.inv_good qq4 qq12 (qq12⁻¹) rfl false false
          have qq18 := fun (qq11 : Tropic.Good qq4 false false qq12) => have qq16 := (Tropic.Step.of_zero qq4 (qq12⁻¹) true (Iff.mpr qq15 qq11) :);
            (@Iff.mp (0 < qq12) (¬Tropic.Good qq4 true true qq12) (Tropic.Op.ltNot qq4 qq13 qq12) hp (Iff.mp qq14 qq16) :)
          let qq19 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ qq7 (@Scale.R.val G 0)
          let qq20 := HB.ell (Slot.I s)
          let qq21 : (Tropic.Basis qq4) := { base := 17, env := Tropic.fork qq4 6 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Slot.mu s - qq7) (Tropic.fork qq4 1 (fun h => qq5) fun h => qq19)) (Tropic.fork qq4 4 (Tropic.fork qq4 3
                                               (fun h => qq12) fun h => qq12⁻¹) (Tropic.fork qq4 5 (fun h => Slot.t s) fun h => qq20))) (Tropic.fork qq4 9 (Tropic.fork qq4 7 (fun h => Slot.t s * Slot.ell s) (Tropic.fork qq4 8 (fun h =>
            step k) fun h => step k + qq12⁻¹)) (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => Tropic.Op.sub qq4 (Slot.t s) (step k + qq12⁻¹)) fun h => Tropic.Op.sub qq4 qq5 qq20) (Tropic.fork qq4 12 (fun h => qq13) fun h => qq7))) }
          have qq22 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq4 qq21 3 qq12 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq21 4 (qq12⁻¹) 17 rfl rfl) (@Eq.refl (Hy ℝ) (qq12⁻¹)) qq18
          have qq23 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq22)
          have qq24 := Tropic.spot_intro qq4 qq21 5 (Slot.t s) 17 rfl rfl
          have qq25 := Tropic.spot_intro qq4 qq21 7 (Slot.t s * Slot.ell s) 17 rfl rfl
          have qq28 := fun (qq26 : Tropic.Good qq4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq4 true true (Slot.t s)) (Tropic.Op.ltNot qq4 qq13 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq4 (Slot.t s) true qq26)
          have qq31 := fun (qq29 : Tropic.Good qq4 false false qq20) => @Iff.mp (0 < qq20) (¬Tropic.Good qq4 true true qq20) (Tropic.Op.ltNot qq4 qq13 qq20) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq4 qq20 true qq29)
          have qq32 := Tropic.Step.prod_nz qq4 (Slot.t s) qq20 (Slot.t s * Slot.ell s) rfl qq28 qq31
          have qq33 := Tropic.Mag.ofMul _ _ _ _ qq24 _ _ (Tropic.spot_intro qq4 qq21 6 qq20 17 rfl rfl) _ _ qq25 rfl qq32
          have qq34 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq33
          have qq35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ (@Tropic.spot_intro qq4 _ 1 qq5 17 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq23 _ qq34)
          let qq38 := Tropic.Step.two qq4
          have qq39 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzPlus qq4 qq21 _ (@Tropic.Lin.radd qq4 qq21 _ _ (@Tropic.spot_intro qq4 qq21 8 _ 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq21 4 (qq12⁻¹) 17 rfl rfl) _ _
            (@Tropic.spot_intro qq4 qq21 9 _ 17 rfl rfl) rfl) _ (@Tropic.Lin.radd qq4 qq21 _ _ (@Tropic.spot_intro qq4 qq21 10 _ 17 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq21 9 _ 17 rfl rfl) _ _ qq24 (@Tropic.Op.subRow qq4 _ _)))
          have qq46 := Tropic.spot_intro qq4 qq21 10 (Tropic.Op.sub qq4 (Slot.t s) (step k + qq12⁻¹)) 17 rfl rfl
          have qq47 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (Slot.t s) (step k + qq12⁻¹))) (Tropic.Op.leSub qq4 (Slot.t s) (step k + qq12⁻¹)) kb
          have qq48 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq46 qq47
          have qq54 := Tropic.Lin.ofZero _ _ true qq20 _ (@Tropic.Lin.rzNeg qq4 qq21 _ (@Tropic.Lin.radd qq4 qq21 _ _ (@Tropic.spot_intro qq4 qq21 11 _ 17 rfl rfl) qq20 _ (Tropic.spot_intro qq4 qq21 6 qq20 17 rfl rfl) qq5 _
            (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) (@Tropic.Op.subRow qq4 qq5 qq20)))
          have qq58 := fun (qq56 : ¬Tropic.Good qq4 true false (Tropic.Op.sub qq4 qq5 qq20)) => @Iff.mp (qq20 < 1) _ (Tropic.Op.ltNot qq4 qq20 qq5) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq4 qq5 qq20)
            (@Tropic.Step.sign_cover qq4 _ qq56))
          have qq59 := Tropic.Lin.ofGood _ _ _ qq20 _ _ _ (@Tropic.spot_intro qq4 qq21 11 _ 17 rfl rfl) (byContradiction qq58)
          have qq62 := fun (qq53 : ¬Tropic.Cmp qq4 qq38 qq20 qq5) => have qq55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) qq53 :); have qq60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 17 1))) qq55 (Tropic.Pack.spot (Nat.pow 17 11)) qq59 :); (Tropic.Lin.finish qq4 qq21 true qq20 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro qq4 qq21 6 qq20 17 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.spot
                                                                                                   (Nat.pow 17 11)))) (Tropic.Lin.plus _ _ _ _ _ qq54 _ qq60) 0 (@Tropic.checked qq4 qq21 _ 17 rfl rfl) (@Iff.mp _ _
            (Tropic.Op.ltNot qq4 qq13 qq20) (HB.ell_pos (Slot.I s))) :)
          have qq63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq21 6 qq20 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) (byContradiction qq62) qq31 (Tropic.Mag.twoMark qq4 (Scale.v G))
          have qq65 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq12 qq5) (Iff.refl (¬Grow (Scale.v G) qq12 1)) g
          have qq66 := Tropic.checked qq4 qq21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))))) 17 rfl rfl
          have qq72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq21 _ (@Tropic.Lin.radd qq4 qq21 qq19 _ (Tropic.spot_intro qq4 qq21 2 qq19 17 rfl rfl) qq13 _ (@Tropic.spot_intro qq4 qq21 12 qq13 17 rfl rfl) qq7 _
            (@Tropic.spot_intro qq4 qq21 13 qq7 17 rfl rfl) (@Tropic.Op.subRow qq4 qq7 qq13))) _ (@Tropic.Lin.rzNeg qq4 qq21 _ (@Tropic.Lin.radd qq4 qq21 _ _ (@Tropic.spot_intro qq4 qq21 0 _ 17 rfl rfl) qq7 _
            (@Tropic.spot_intro qq4 qq21 13 qq7 17 rfl rfl) _ _ qq25 (@Tropic.Op.subRow qq4 _ qq7)))
          have qq73 := Tropic.Lin.ofGood _ _ false qq19 false _ _ (Tropic.spot_intro qq4 qq21 12 qq13 17 rfl rfl) rfl
          have qq74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq19 _ qq72) (Tropic.Pack.spot (Nat.pow 17 12)) qq73
          have qq76 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl)
          have qq79 := fun (qq77 : ¬Tropic.Cmp qq4 (Scale.v G) qq5 qq19) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq19) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) qq9)) (@Iff.mpr _ _ (@Iff.refl _) qq77)
          have qq80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq21 2 qq19 17 rfl rfl) (byContradiction qq79) qq10 (Tropic.Mag.rootMark qq4 (Scale.v G))
          have qq81 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq76
          have qq82 := Tropic.Mag.plus _ _ _ _ qq80 _ qq23
          have qq88 := Tropic.spot_intro qq4 qq21 0 (Slot.mu s - qq7) 17 rfl rfl
          have qq91 := Tropic.Step.cmp_link _ _ _ _ (byContradiction qq79) qq10
          have qq96 := fun (qq1 : ¬0 < step k) => have qq42 := (fun (qq40 : ¬Tropic.Good qq4 true true (step k)) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq4 qq13 _) qq40) :); have qq43 := (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _
            (Tropic.spot_intro qq4 qq21 8 (step k) 17 rfl rfl) (byContradiction qq42) :); have qq44 := (Tropic.Lin.plus _ _ _ _ _ qq39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) qq43 :); have qq51 := (fun
            (qq37 : ¬Tropic.Cmp qq4 qq38 (Slot.t s) qq12⁻¹) => have qq45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq21 4 (qq12⁻¹) 17 rfl rfl) qq37 :); have qq49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 17 4))) qq45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) qq48 :); (Tropic.Lin.finish qq4 qq21 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 17 5)) qq24 (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ qq44 _ qq49) 0 (@Tropic.checked qq4 qq21 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 qq13 (Slot.t s))
            (Slot.t_pos s)) :) :); have qq52 := (Tropic.Mag.weak _ _ _ _ _ _ qq24 _ _ (Tropic.spot_intro qq4 qq21 4 (qq12⁻¹) 17 rfl rfl) (byContradiction qq51) qq28 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq68 := (fun
            (qq2 : ¬Tropic.Cmp qq4 (Scale.v G) (Slot.t s * Slot.ell s) qq5) => have qq36 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) _ _ qq25 qq2 qq10 :);
            have qq64 := (Tropic.Mag.plus _ _ _ _ qq36 _ (Tropic.Mag.plus _ _ _ _ qq52 _ qq63) :); have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) _ _
            (Tropic.spot_intro qq4 qq21 3 qq12 17 rfl rfl) qq65 qq10 _ (Tropic.Mag.plus _ _ _ _ qq35 _ qq64) qq66 :); (Tropic.Mag.finish _ _ qq67 :) :); have qq69 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Slot.mu s))
            (byContradiction qq68) :); have qq70 := (@Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq5 (Slot.mu s - qq7)) (@Iff.refl _) qq69 :); have qq86 := (fun (qq75 : Tropic.Cmp qq4 qq38 qq19 (Slot.t s * Slot.ell s)) =>
            have qq83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 qq21 _ _ qq34 _ qq52) _ (@Tropic.Mag.plus qq4 qq21 _ _ qq63 _ (@Tropic.Mag.weak qq4 qq21 _ qq38 qq19 _ (Tropic.spot_intro qq4 qq21 2 qq19 17 rfl rfl) _ _ qq25 qq75
            (@Tropic.Step.cmp_link qq4 _ qq5 qq19 (byContradiction qq79) qq10) (Tropic.Mag.twoMark qq4 (Scale.v G)))) :); have qq84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq81 _ qq82) _ qq83 :);
            have qq85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq21 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq21 3 qq12 17 rfl rfl) qq65 qq10 _ qq84 (@Tropic.checked qq4 qq21 _ 17 rfl rfl) :);
            (Tropic.Mag.finish _ _ qq85 :) :); have qq87 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq25 qq86 :); have qq93 := (fun (qq71 : ¬Tropic.Cmp qq4 qq38 qq19 (Slot.mu s - qq7)) =>
            have qq89 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq88 qq71 :); have qq90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) qq87 (Tropic.Pack.spot (Nat.pow 17 0)) qq89 :);
            (Tropic.Lin.finish qq4 qq21 false qq19 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro qq4 qq21 2 qq19 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))
            (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ qq74 _ qq90) 0 (@Tropic.checked qq4 qq21 _ 17 rfl rfl) qq91 :) :); have qq94 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq93) qq91 :);
            have qq95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) qq70 qq94 _ (@Tropic.Mag.plus qq4 qq21 _ _ qq80 _ (@Tropic.Mag.weak qq4 qq21 _ qq38 qq19 _
            (Tropic.spot_intro qq4 qq21 2 qq19 17 rfl rfl) _ _ qq88 (byContradiction qq93) qq91 (Tropic.Mag.twoMark qq4 (Scale.v G)))) (@Tropic.checked qq4 qq21 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq95 :)
          exact byContradiction qq96)⟩
  have tsi : s.t =ₐ[G.v] t.t := by rw [tt]; (set_option backward.isDefEq.respectTransparency false in
                                             have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                             let qq5 := Tropic.Step.two qq4
                                             let qq6 := Slot.t s - step k
                                             let qq8 := Tropic.Step.one qq4
                                             have qq10 := fun (qq7 : Tropic.Good qq4 false false qq8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq7)
                                             let qq11 := Tropic.Op.sub qq4 (Slot.t s) (step k + (hnatCast n)⁻¹)
                                             let qq12 : (Tropic.Basis qq4) := { base := 13, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => (hnatCast n)⁻¹) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq11) fun h =>
                                                                                  qq8)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => hnatCast n) fun h => step k) (Tropic.fork qq4 6 (fun h => Slot.t s) (Tropic.fork qq4 7 (fun h =>
                                               step k + (hnatCast n)⁻¹) fun h => Tropic.Op.sub qq4 (step k) (Slot.t s)))) }
                                             have qq13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq12 3 qq8 13 rfl rfl)
                                             have qq14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq13) 2
                                             have qq18 := Tropic.spot_intro qq4 qq12 4 (hnatCast n) 13 rfl rfl
                                             have qq19 := Tropic.spot_intro qq4 qq12 0 ((hnatCast n)⁻¹) 13 rfl rfl
                                             have qq20 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) (hnatCast n) qq8) (Iff.refl (¬Grow (Scale.v G) (hnatCast n) 1)) g
                                             have qq21 := Tropic.Mag.ofInv _ _ _ _ qq18 _ _ qq19 rfl (Tropic.Step.cmp_z _ _ _ _ qq20)
                                             have qq22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq21)
                                             have qq26 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                             have qq31 := fun (qq29 : Tropic.Good qq4 false false (hnatCast n)⁻¹) => Tropic.Step.cmp_z _ _ _ _ qq20 (@Iff.mp _ _ (@Tropic.Step.inv_good qq4 _ _ rfl _ _) qq29)
                                             have qq33 := Tropic.spot_intro qq4 qq12 6 (Slot.t s) 13 rfl rfl
                                             have qq34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 5 (step k) 13 rfl rfl) _ _ qq33 (Tropic.Op.subRow qq4 (Slot.t s) (step k))
                                             have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 _ _ (Tropic.spot_intro qq4 qq12 5 (step k) 13 rfl rfl) _ _ qq19 _ _
                                               (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 qq11 _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) _ _
                                               (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) _ _ qq33 (@Tropic.Op.subRow qq4 _ _)))
                                             have qq36 := Tropic.Lin.ofZero _ _ false qq6 _ (Tropic.Lin.rzPlus _ _ _ qq34 _ qq35)
                                             have qq44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq12 _ _ (@Tropic.spot_intro qq4 qq12 8 _ 13 rfl rfl) _ _ qq33 _ _ (Tropic.spot_intro qq4 qq12 5 (step k) 13 rfl rfl)
                                               (@Tropic.Op.subRow qq4 _ _)) _ (@Tropic.Lin.rzPlus qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 _ _ (Tropic.spot_intro qq4 qq12 5 (step k) 13 rfl rfl) _ _ qq19 _ _
                                               (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) rfl) _ (@Tropic.Lin.radd qq4 qq12 qq11 _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) _ _ qq33
                                               (@Tropic.Op.subRow qq4 _ _)))
                                             have qq45 := Tropic.spot_intro qq4 qq12 8 (Tropic.Op.sub qq4 (step k) (Slot.t s)) 13 rfl rfl
                                             have qq46 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (step k) (Slot.t s))) (Tropic.Op.leSub qq4 (step k) (Slot.t s)) ka
                                             have qq57 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 2)))))) 13 rfl rfl
                                             have qq59 := fun (qq1 : ¬AlmostEq (Scale.v G) (Slot.t s) (step k)) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq4 (Scale.v G) qq8 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :);
                                               have qq17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 3 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) (byContradiction qq16) qq10 (Tropic.Mag.rootMark qq4
                                               (Scale.v G)) :); have qq23 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq16) qq10 :); have qq28 := (fun (qq2 : Tropic.Cmp qq4 qq5 qq6 (hnatCast n)⁻¹) =>
                                               have qq24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) _ _ qq19 qq2 qq23 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq25 := (Tropic.Mag.plus _ _ _ _
                                               (Tropic.Mag.plus _ _ _ _ qq14 _ qq17) _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq24) :); have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (Tropic.spot_intro qq4 qq12 3 qq8 13 rfl rfl) _ _ qq18 qq20 qq10 _ qq25 qq26 :); (Tropic.Mag.finish _ _ qq27 :) :); have qq37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq19 qq28 :);
                                               have qq41 := (fun (qq32 : ¬Tropic.Cmp qq4 qq5 qq6 qq11) => have qq38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) qq32 :);
                                               have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) qq37 (Tropic.Pack.spot (Nat.pow 13 2)) qq38 :); (Tropic.Lin.finish qq4 qq12 false qq6 false (Tropic.Pack.spot
                                               (Nat.pow 13 1)) (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot
                                               (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                               (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                               (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2))))
                                               (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq39) 0 (@Tropic.checked qq4 qq12 _ 13 rfl rfl) qq23 :) :); have qq42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) _ _
                                               (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) (byContradiction qq41) qq23 (Tropic.Mag.rootMark qq4 qq5) :); have qq52 := (fun (qq49 : Tropic.Good qq4 true false qq11) =>
                                               have qq50 := (Tropic.Step.sign_zero _ _ qq49 (@Iff.mp _ _ (@Tropic.Op.leSub qq4 _ _) kb) :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq41) qq23 qq50 :) :); have qq54 := (fun
                                               (qq43 : ¬Tropic.Cmp qq4 qq5 qq11 (hnatCast n)⁻¹) => have qq47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq45 qq46)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq19 qq43) :); have qq48 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true qq11 _ qq44) _ qq47 :); (Tropic.Lin.finish qq4 qq12 true qq11 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl)
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) qq48 0 (@Tropic.checked qq4 qq12 _ 13 rfl rfl) qq52 :) :);
                                               have qq55 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq41) qq23 :); have qq56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) _ _ qq19
                                               (byContradiction qq54) qq55 (Tropic.Mag.rootMark qq4 qq5) :); have qq58 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq19 _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) qq28 qq31 _
                                               (Tropic.Mag.plus _ _ _ _ qq42 _ qq56) qq57 :); (Tropic.Mag.finish _ _ qq58 :)
                                             exact byContradiction qq59)
  have ell : s.ell =ₐ[G.v] t.ell := by
    rw [log,log]
    have a : hlog s.a =ₐ[G.v] hlog t.a := log_close s.a_pos t.a_pos hs.2.1 (by rw [ta]; (set_option backward.isDefEq.respectTransparency false in
                                                                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                         let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                         let qq5 := Tropic.Step.one qq4
                                                                                         have qq7 := fun (qq2 : Tropic.Good qq4 false false qq5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq2)
                                                                                         let qq8 := Slot.a s - step i
                                                                                         let qq9 : (Hy ℝ) := (hnatCast n)⁻¹
                                                                                         let qq10 := Tropic.Op.sub qq4 (step i) (Slot.a s + qq9)
                                                                                         let qq11 : (Tropic.Basis qq4) := { base := 13, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq5) fun h => hnatCast n)
                                                                                                                              (Tropic.fork qq4 2 (fun h => qq8) fun h => qq9)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => step i) fun h =>
                                                                                           HB.a (Slot.I s)) (Tropic.fork qq4 6 (fun h => Slot.a s + qq9) fun h => qq10)) }
                                                                                         have qq12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq11 0 qq5 13 rfl rfl)
                                                                                         have qq13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq12) 2
                                                                                         have qq17 := Tropic.spot_intro qq4 qq11 1 (hnatCast n) 13 rfl rfl
                                                                                         have qq18 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) (hnatCast n) qq5) (Iff.refl (¬Grow (Scale.v G) (hnatCast n) 1)) g
                                                                                         have qq19 := Tropic.Mag.ofInv _ _ _ _ qq17 _ _ (Tropic.spot_intro qq4 qq11 3 qq9 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq9)
                                                                                           (Tropic.Step.cmp_z _ _ _ _ qq18)
                                                                                         have qq20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq19)
                                                                                         have qq22 := Tropic.spot_intro qq4 qq11 5 (HB.a (Slot.I s)) 13 rfl rfl
                                                                                         have qq23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq11 2 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 4 (step i) 13 rfl rfl) _ _ qq22
                                                                                           (Tropic.Op.subRow qq4 (HB.a (Slot.I s)) (step i))
                                                                                         have qq24 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzPlus qq4 qq11 _ (@Tropic.Lin.radd qq4 qq11 _ _ qq22 qq9 _
                                                                                           (Tropic.spot_intro qq4 qq11 3 qq9 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 6 _ 13 rfl rfl) rfl) _ (@Tropic.Lin.radd qq4 qq11 qq10 _
                                                                                           (@Tropic.spot_intro qq4 qq11 7 qq10 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq11 6 _ 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 4
                                                                                           (step i) 13 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                                                                         have qq26 := @Iff.mp _ (Tropic.Good qq4 true true qq10) (Tropic.Op.leSub qq4 (step i) (Slot.a s + qq9)) ib
                                                                                         have qq27 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq4 qq11 7 qq10 13 rfl rfl) qq26
                                                                                         have qq39 := Tropic.checked qq4 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 13 2))))))) 13 rfl rfl
                                                                                         have qq41 := fun (qq1 : ¬AlmostEq (Scale.v G) (Slot.a s) (step i)) => have qq15 := (fun (qq14 : ¬Tropic.Cmp qq4 (Scale.v G) qq5 qq8) => qq1
                                                                                           (@Iff.mpr _ _ (@Iff.refl _) qq14) :); have qq16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 0 qq5 13 rfl rfl) _ _
                                                                                           (Tropic.spot_intro qq4 qq11 2 qq8 13 rfl rfl) (byContradiction qq15) qq7 (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq33 := (fun
                                                                                           (qq30 : Tropic.Good qq4 true false qq8) => have qq31 := (Tropic.Step.sign_zero _ _ qq30 (@Iff.mp _ _ (@Tropic.Op.leSub qq4 _ _) ia) :);
                                                                                           (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq15) qq7 qq31 :) :); have qq35 := (fun (qq21 : ¬Tropic.Cmp qq4 (Tropic.Step.two qq4) qq8 qq9) =>
                                                                                           have qq25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq11 3 qq9 13 rfl rfl) qq21 :);
                                                                                           have qq28 := (Tropic.Lin.plus qq4 qq11 true qq8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) qq25 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 13 7))) qq27 :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq8 _ qq24) _ qq28 :);
                                                                                           (Tropic.Lin.finish qq4 qq11 true qq8 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro qq4 qq11 2 qq8 13 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                                                           (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
                                                                                           (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) qq29 0 (@Tropic.checked qq4 qq11 _ 13 rfl rfl) qq33 :) :);
                                                                                           have qq36 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq15) qq7 :); have qq37 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                           (Tropic.spot_intro qq4 qq11 2 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 3 qq9 13 rfl rfl) (byContradiction qq35) qq36 (Tropic.Mag.twoMark qq4
                                                                                           (Scale.v G)) :); have qq38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq13 _ qq16) _ (Tropic.Mag.plus _ _ _ _ qq20 _ qq37) :);
                                                                                           have qq40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 0 qq5 13 rfl rfl) _ _ qq17 qq18 qq7 _ qq38 qq39 :);
                                                                                           (Tropic.Mag.finish _ _ qq40 :)
                                                                                         exact byContradiction qq41))
    have b : hlog s.b =ₐ[G.v] hlog t.b := log_close s.b_pos t.b_pos (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                         let qq5 := Tropic.Step.two qq4
                                                                         let qq6 := HB.a (Slot.I s)
                                                                         let qq7 := HB.b (Slot.I s)
                                                                         have qq9 := Tropic.Step.inv_good qq4 qq6 ((Slot.a s)⁻¹) rfl true true
                                                                         have qq10 := Tropic.Step.inv_good qq4 qq6 ((Slot.a s)⁻¹) rfl false false
                                                                         have qq13 := fun (qq8 : Tropic.Good qq4 false false qq6) => have qq11 := (Tropic.Step.of_zero qq4 ((Slot.a s)⁻¹) true (Iff.mpr qq10 qq8) :);
                                                                           (@Iff.mp (0 < qq6) (¬Tropic.Good qq4 true true qq6) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq6) (HB.a_pos (Slot.I s)) (Iff.mp qq9 qq11) :)
                                                                         let qq14 := Tropic.Step.one qq4
                                                                         have qq15 := Tropic.Step.cmp_link qq4 (Scale.v G) qq6 qq14 (@And.left _ _ hs) qq13
                                                                         have qq17 := Tropic.Step.inv_good qq4 qq7 ((Slot.b s)⁻¹) rfl false false
                                                                         have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let qq21 := Tropic.Op.sub qq4 qq7 (2 * Slot.a s)
                                                                         let qq22 : (Tropic.Basis qq4) := { base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq7) fun h => qq6) (Tropic.fork qq4 2 (fun h =>
                                                                                                              qq21) fun h => qq14)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => (Slot.b s)⁻¹) fun h => (Slot.a s)⁻¹) (Tropic.fork qq4 6
                                                                           (fun h => 2 * Slot.a s) fun h => Tropic.Op.sub qq4 qq7 qq6)) }
                                                                         have qq23 := Tropic.spot_intro qq4 qq22 4 ((Slot.b s)⁻¹) 17 rfl rfl
                                                                         have qq26 := Tropic.spot_intro qq4 qq22 5 ((Slot.a s)⁻¹) 17 rfl rfl
                                                                         have qq27 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) _ _ qq26 rfl qq13
                                                                         have qq28 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq27
                                                                         have qq31 := fun (qq29 : Tropic.Good qq4 false false (Slot.a s)⁻¹) => @Iff.mp (0 < qq6) (¬Tropic.Good qq4 true true qq6) (Tropic.Op.ltNot qq4
                                                                           (Tropic.Step.zero qq4) qq6) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ qq9 (@Tropic.Step.of_zero qq4 _ _ qq29))
                                                                         have qq32 := Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ (Tropic.spot_intro qq4 qq22 3 qq14 17 rfl rfl) (And.left (@And.right _ _ hs)) qq31 (Tropic.Mag.rootMark qq4
                                                                           (Scale.v G))
                                                                         have qq35 := Tropic.checked qq4 qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) 17 rfl rfl
                                                                         have qq39 := Tropic.spot_intro qq4 qq22 6 (2 * Slot.a s) 17 rfl rfl
                                                                         have qq40 := Tropic.Op.scaleMul qq4 2 qq6 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow qq4 2)
                                                                         have qq41 := Tropic.Lin.rscale _ _ _ _ qq39 _ _ (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) _ _ qq40
                                                                         have qq42 := Tropic.Lin.rzPlus _ _ _ qq41 _ (@Tropic.Lin.rzNeg qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 qq21 _
                                                                           (Tropic.spot_intro qq4 qq22 2 qq21 17 rfl rfl) _ _ qq39 qq7 _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) (@Tropic.Op.subRow qq4 qq7 _)))
                                                                         have qq55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq4 qq22 _ (@Tropic.Lin.radd qq4 qq22 _ _ (@Tropic.spot_intro qq4 qq22 7 _ 17 rfl rfl) qq6 _
                                                                           (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) qq7 _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) (@Tropic.Op.subRow qq4 qq7 qq6))) 2
                                                                         have qq56 := Tropic.Lin.rzPlus _ _ _ qq55 _ (@Tropic.Lin.rzPlus qq4 qq22 _ (@Tropic.Lin.rzNeg qq4 qq22 _ qq41) _ (@Tropic.Lin.radd qq4 qq22 qq21 _
                                                                           (Tropic.spot_intro qq4 qq22 2 qq21 17 rfl rfl) _ _ qq39 qq7 _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) (@Tropic.Op.subRow qq4 qq7 _)))
                                                                         have qq60 := fun (qq58 : ¬Tropic.Good qq4 true false (Tropic.Op.sub qq4 qq7 qq6)) => Iff.mp (Tropic.Op.ltNot qq4 qq6 qq7) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                           (@Tropic.Op.leSub qq4 qq7 qq6) (@Tropic.Step.sign_cover qq4 _ qq58))
                                                                         have qq61 := Tropic.Lin.ofGood _ _ _ qq21 _ _ _ (@Tropic.spot_intro qq4 qq22 7 _ 17 rfl rfl) (byContradiction qq60)
                                                                         have qq62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) qq61 2
                                                                         have qq73 := Tropic.checked qq4 qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                                                                         have qq75 := fun (qq1 : ¬Scale.Mod G (Slot.b s)⁻¹) => have qq19 := (fun (qq16 : Tropic.Good qq4 false false qq7) => Tropic.Step.cmp_z qq4 (Scale.v G)
                                                                           ((Slot.b s)⁻¹) qq14 qq1 (Iff.mpr qq17 qq16) :); have qq24 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) _ _ qq23 (@Eq.refl (NSA.Obj.El
                                                                           (fixed ℝ)) ((Slot.b s)⁻¹)) qq19 :); have qq25 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq24) :); have qq37 := (fun
                                                                           (qq2 : Tropic.Cmp qq4 qq5 qq6 qq7) => have qq33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) _ _
                                                                           (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) qq2 qq13 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq34 := (Tropic.Mag.plus _ _ _ _
                                                                           (Tropic.Mag.plus _ _ _ _ qq25 _ qq28) _ (Tropic.Mag.plus _ _ _ _ qq32 _ qq33) :); have qq36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro qq4 qq22 3 qq14 17 rfl rfl) _ _ qq23 qq1 qq15 _ qq34 qq35 :); (Tropic.Mag.finish _ _ qq36 :) :); have qq46 := (fun
                                                                           (qq43 : Tropic.Promo qq4 true qq6 qq7) => have qq44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq25 _ qq28) _ (@Tropic.Mag.plus qq4 qq22 _ _ qq32 _
                                                                           (@Tropic.Mag.weak qq4 qq22 _ qq5 qq6 _ (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) qq7 _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl)
                                                                           (@Tropic.Step.promo_cmp qq4 qq6 qq7 _ qq43) qq13 (Tropic.Mag.twoMark qq4 (Scale.v G)))) :); have qq45 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro qq4 qq22 3 qq14 17 rfl rfl) _ _ qq23 qq1 qq15 _ qq44 qq35 :); (Tropic.Mag.finish _ _ qq45 :) :); have qq47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                           (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) qq46 :); have qq52 := (fun (qq38 : ¬Tropic.Cmp qq4 qq5 qq6 qq21) =>
                                                                           have qq48 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq4 qq22 2 qq21 17 rfl rfl) qq38 :); have qq49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 17 0))) qq47 (Tropic.Pack.spot (Nat.pow 17 2)) qq48 :); have qq50 := (Tropic.Lin.plus _ _ _ _ _
                                                                           (Tropic.Lin.ofZero _ _ true qq6 _ qq42) _ qq49 :); (Tropic.Lin.finish qq4 qq22 true qq6 true (Tropic.Pack.spot (Nat.pow 17 1))
                                                                           (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 6)) 1)
                                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                                                           (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
                                                                           (Tropic.Pack.spot (Nat.pow 17 2)))) qq50 1 (@Tropic.checked qq4 qq22 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq6) (HB.a_pos
                                                                           (Slot.I s))) :) :); have qq53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 2 qq21 17 rfl rfl)
                                                                           (byContradiction qq52) qq13 (Tropic.Mag.rootMark qq4 qq5) :); have qq68 := (fun (qq65 : Tropic.Good qq4 true false qq21) =>
                                                                           have qq66 := (Tropic.Step.sign_zero _ _ qq65 (@Iff.mp _ _ (@Tropic.Op.leSub qq4 qq7 _) (@Params.b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
                                                                           (byContradiction qq52) qq13 qq66 :) :); have qq70 := (fun (qq54 : ¬Tropic.Cmp qq4 qq5 qq21 qq7) => have qq57 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                           (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) qq54 :); have qq63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) qq57 _ qq62 :);
                                                                           have qq64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq21 _ qq56) _ qq63 :); (Tropic.Lin.finish qq4 qq22 true qq21 false (Tropic.Pack.spot
                                                                           (Nat.pow 17 2)) (Tropic.spot_intro qq4 qq22 2 qq21 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) 2) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                           (Nat.pow 17 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 17 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 7)) 2))) qq64 0
                                                                           (@Tropic.checked qq4 qq22 _ 17 rfl rfl) qq68 :) :); have qq71 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq52) qq13 :);
                                                                           have qq72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 2 qq21 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl)
                                                                           (byContradiction qq70) qq71 (Tropic.Mag.rootMark qq4 qq5) :); have qq74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq22 0 qq7 17 rfl rfl) _ _
                                                                           (Tropic.spot_intro qq4 qq22 1 qq6 17 rfl rfl) qq37 qq19 _ (Tropic.Mag.plus _ _ _ _ qq53 _ qq72) qq73 :); (Tropic.Mag.finish _ _ qq74 :)
                                                                         exact byContradiction qq75))
      (by rw [tb]; (set_option backward.isDefEq.respectTransparency false in
                    have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                    let qq5 := Tropic.Step.two qq4
                    let qq6 := Slot.b s - step j
                    let qq8 := Tropic.Step.one qq4
                    have qq10 := fun (qq7 : Tropic.Good qq4 false false qq8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq7)
                    let qq11 := Tropic.Op.sub qq4 (HB.b (Slot.I s)) (step j + (hnatCast n)⁻¹)
                    let qq12 : (Tropic.Basis qq4) := { base := 13, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => (hnatCast n)⁻¹) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq11) fun h => qq8)) (Tropic.fork qq4 5
                      (Tropic.fork qq4 4 (fun h => hnatCast n) fun h => step j) (Tropic.fork qq4 6 (fun h => HB.b (Slot.I s)) (Tropic.fork qq4 7 (fun h => step j + (hnatCast n)⁻¹) fun h => Tropic.Op.sub qq4 (step j) (HB.b (Slot.I s))))) }
                    have qq13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq12 3 qq8 13 rfl rfl)
                    have qq14 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq13) 2
                    have qq18 := Tropic.spot_intro qq4 qq12 4 (hnatCast n) 13 rfl rfl
                    have qq19 := Tropic.spot_intro qq4 qq12 0 ((hnatCast n)⁻¹) 13 rfl rfl
                    have qq20 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) (hnatCast n) qq8) (Iff.refl (¬Grow (Scale.v G) (hnatCast n) 1)) g
                    have qq21 := Tropic.Mag.ofInv _ _ _ _ qq18 _ _ qq19 rfl (Tropic.Step.cmp_z _ _ _ _ qq20)
                    have qq22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq21)
                    have qq26 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                      (Tropic.Pack.spot (Nat.pow 13 3)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                    have qq31 := fun (qq29 : Tropic.Good qq4 false false (hnatCast n)⁻¹) => Tropic.Step.cmp_z _ _ _ _ qq20 (@Iff.mp _ _ (@Tropic.Step.inv_good qq4 _ _ rfl _ _) qq29)
                    have qq33 := Tropic.spot_intro qq4 qq12 6 (HB.b (Slot.I s)) 13 rfl rfl
                    have qq34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 5 (step j) 13 rfl rfl) _ _ qq33 (Tropic.Op.subRow qq4 (HB.b (Slot.I s)) (step j))
                    have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 _ _ (Tropic.spot_intro qq4 qq12 5 (step j) 13 rfl rfl) _ _ qq19 _ _ (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) rfl)) _
                      (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 qq11 _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) _ _ qq33 (@Tropic.Op.subRow qq4 _ _)))
                    have qq36 := Tropic.Lin.ofZero _ _ false qq6 _ (Tropic.Lin.rzPlus _ _ _ qq34 _ qq35)
                    have qq44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 qq12 _ _ (@Tropic.spot_intro qq4 qq12 8 _ 13 rfl rfl) _ _ qq33 _ _ (Tropic.spot_intro qq4 qq12 5 (step j) 13 rfl rfl) (@Tropic.Op.subRow qq4 _ _)) _
                      (@Tropic.Lin.rzPlus qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 _ _ (Tropic.spot_intro qq4 qq12 5 (step j) 13 rfl rfl) _ _ qq19 _ _ (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) rfl) _ (@Tropic.Lin.radd qq4 qq12 qq11 _
                      (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq12 7 _ 13 rfl rfl) _ _ qq33 (@Tropic.Op.subRow qq4 _ _)))
                    have qq45 := Tropic.spot_intro qq4 qq12 8 (Tropic.Op.sub qq4 (step j) (HB.b (Slot.I s))) 13 rfl rfl
                    have qq46 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (step j) (HB.b (Slot.I s)))) (Tropic.Op.leSub qq4 (step j) (HB.b (Slot.I s))) ja
                    have qq57 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                    have qq59 := fun (qq1 : ¬AlmostEq (Scale.v G) (Slot.b s) (step j)) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq4 (Scale.v G) qq8 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :); have qq17 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro qq4 qq12 3 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) (byContradiction qq16) qq10 (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq23 := (Tropic.Step.cmp_link _ _ _ _
                      (byContradiction qq16) qq10 :); have qq28 := (fun (qq2 : Tropic.Cmp qq4 qq5 qq6 (hnatCast n)⁻¹) => have qq24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) _ _ qq19 qq2 qq23
                      (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq25 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq14 _ qq17) _ (Tropic.Mag.plus _ _ _ _ qq22 _ qq24) :); have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro qq4 qq12 3 qq8 13 rfl rfl) _ _ qq18 qq20 qq10 _ qq25 qq26 :); (Tropic.Mag.finish _ _ qq27 :) :); have qq37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq19 qq28 :); have qq41 := (fun
                      (qq32 : ¬Tropic.Cmp qq4 qq5 qq6 qq11) => have qq38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) qq32 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                      (Nat.pow 13 0)) qq37 (Tropic.Pack.spot (Nat.pow 13 2)) qq38 :); (Tropic.Lin.finish qq4 qq12 false qq6 false (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2))))
                      (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq39) 0 (@Tropic.checked qq4 qq12 _ 13 rfl rfl) qq23 :) :); have qq42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) _ _
                      (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) (byContradiction qq41) qq23 (Tropic.Mag.rootMark qq4 qq5) :); have qq52 := (fun (qq49 : Tropic.Good qq4 true false qq11) => have qq50 := (Tropic.Step.sign_zero _ _ qq49
                      (@Iff.mp _ _ (@Tropic.Op.leSub qq4 _ _) jb) :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq41) qq23 qq50 :) :); have qq54 := (fun (qq43 : ¬Tropic.Cmp qq4 qq5 qq11 (hnatCast n)⁻¹) =>
                      have qq47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq45 qq46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                      (Tropic.Lin.ofSmall _ _ true _ true _ _ qq19 qq43) :); have qq48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq11 _ qq44) _ qq47 :); (Tropic.Lin.finish qq4 qq12 true qq11 false (Tropic.Pack.spot
                      (Nat.pow 13 2)) (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 6)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) qq48 0 (@Tropic.checked qq4 qq12 _ 13 rfl rfl) qq52 :) :); have qq55 := (Tropic.Step.cmp_link _ _ _ _
                      (byContradiction qq41) qq23 :); have qq56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 2 qq11 13 rfl rfl) _ _ qq19 (byContradiction qq54) qq55 (Tropic.Mag.rootMark qq4 qq5) :);
                      have qq58 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq19 _ _ (Tropic.spot_intro qq4 qq12 1 qq6 13 rfl rfl) qq28 qq31 _ (Tropic.Mag.plus _ _ _ _ qq42 _ qq56) qq57 :); (Tropic.Mag.finish _ _ qq58 :)
                    exact byContradiction qq59))
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := hlog (Slot.b s) - hlog (Slot.a s)
     let qq3 := hlog (Slot.b t) - hlog (Slot.a t)
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := Tropic.Step.two qq6
     let qq8 := qq2 - qq3
     let qq9 := hlog (Slot.b s) - hlog (Slot.b t)
     have qq10 := Tropic.Op.subRow qq6 (hlog (Slot.b s)) (hlog (Slot.a s))
     let qq11 := Tropic.Step.one qq6
     let qq12 := hlog (Slot.a s) - hlog (Slot.a t)
     let qq13 : (Tropic.Basis qq6) := { base := 19, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq9) fun h => qq11) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq2) fun h => hlog (Slot.a s))))
                                          (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => hlog (Slot.b s)) fun h => qq3) (Tropic.fork qq6 7 (fun h => hlog (Slot.a t)) (Tropic.fork qq6 8 (fun h => hlog (Slot.b t)) fun h => qq12))) }
     have qq14 := Tropic.spot_intro qq6 qq13 4 (hlog (Slot.a s)) 19 rfl rfl
     have qq15 := Tropic.spot_intro qq6 qq13 5 (hlog (Slot.b s)) 19 rfl rfl
     have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 3 qq2 19 rfl rfl) _ _ qq14 _ _ qq15 qq10
     have qq17 := Tropic.spot_intro qq6 qq13 7 (hlog (Slot.a t)) 19 rfl rfl
     have qq18 := Tropic.spot_intro qq6 qq13 8 (hlog (Slot.b t)) 19 rfl rfl
     have qq19 := Tropic.Op.subRow qq6 (hlog (Slot.b t)) (hlog (Slot.a t))
     have qq20 := Tropic.Lin.radd qq6 qq13 qq3 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro qq6 qq13 6 qq3 19 rfl rfl) (hlog (Slot.a t)) (Tropic.Pack.spot (Nat.pow 19 7)) qq17 (hlog (Slot.b t)) (Tropic.Pack.spot
       (Nat.pow 19 8)) qq18 qq19
     have qq21 := Tropic.Lin.rzNeg qq6 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) qq20
     have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 2 qq8 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 6 qq3 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 3 qq2 19 rfl rfl) (Tropic.Op.subRow qq6 qq2 qq3)
     have qq23 := Tropic.Op.subRow qq6 (hlog (Slot.a s)) (hlog (Slot.a t))
     have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 9 qq12 19 rfl rfl) _ _ qq17 _ _ qq14 qq23
     have qq25 := Tropic.Lin.rzPlus _ _ _ qq24 _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 qq9 _ (@Tropic.spot_intro qq6 qq13 0 qq9 19 rfl rfl) _ _ qq18 _ _ qq15 (@Tropic.Op.subRow qq6 _ _)))
     have qq26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq16 _ qq21) _ (Tropic.Lin.rzPlus _ _ _ qq22 _ qq25)
     have qq30 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq11 qq9) (@Iff.refl _) b
     have qq32 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq11 qq12) (@Iff.refl _) a
     have qq35 := Tropic.checked qq6 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
     have qq46 := Tropic.checked qq6 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
     have qq48 := fun (qq1 : ¬AlmostEq (Scale.v G) qq2 qq3) => have qq29 := (fun (qq28 : ¬Tropic.Cmp qq6 (Scale.v G) qq11 qq8) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq28) :); have qq31 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq29)
       (Tropic.Step.cmp_z _ _ _ _ qq30) :); have qq33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 1 qq11 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 2 qq8 19 rfl rfl) (byContradiction qq29) (Tropic.Step.cmp_z _ _ _ _ qq30)
       (Tropic.Mag.rootMark qq6 (Scale.v G)) :); have qq37 := (fun (qq27 : Tropic.Cmp qq6 qq7 qq8 qq12) => have qq34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 2 qq8 19 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq13 9 qq12 19 rfl rfl) qq27 qq31 (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 9 qq12 19 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq13 1 qq11 19 rfl rfl) qq32 (Tropic.Step.cmp_link _ _ _ _ qq27 qq31) _ (Tropic.Mag.plus _ _ _ _ qq33 _ qq34) qq35 :); (Tropic.Mag.finish _ _ qq36 :) :);
       have qq38 := (Tropic.Lin.ofSmall qq6 qq13 false qq8 true qq12 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro qq6 qq13 9 qq12 19 rfl rfl) qq37 :); have qq43 := (fun (qq4 : ¬Tropic.Cmp qq6 qq7 qq8 qq9) =>
       have qq39 := (Tropic.Lin.ofSmall qq6 qq13 false qq8 false qq9 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro qq6 qq13 0 qq9 19 rfl rfl) qq4 :); have qq40 := (Tropic.Lin.plus qq6 qq13 false qq8 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 9))) qq38 (Tropic.Pack.spot (Nat.pow 19 0)) qq39 :); have qq41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq8 _ qq26) _ qq40 :); (Tropic.Lin.finish qq6 qq13 false qq8 false
       (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro qq6 _ 2 qq8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
       (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
       (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) qq41 0
       (@Tropic.checked qq6 qq13 _ 19 rfl rfl) qq31 :) :); have qq44 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq43) qq31 :); have qq45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 2 qq8 19 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq13 0 qq9 19 rfl rfl) (byContradiction qq43) qq31 (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 0 qq9 19 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq13 1 qq11 19 rfl rfl) qq30 qq44 _ (Tropic.Mag.plus _ _ _ _ qq33 _ qq45) qq46 :); (Tropic.Mag.finish _ _ qq47 :)
     exact byContradiction qq48)
  have me : s.mu =ₐ[G.v] t.mu := tsi.mul ell (by (set_option backward.isDefEq.respectTransparency false in
                                                  have qq2 := fun (qq1 : ¬Grow (Scale.v G) (Slot.t s) 1) => qq1 (And.right (@And.right _ _ hs))
                                                  exact byContradiction qq2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                                                                   let qq4 := Tropic.Step.one qq3
                                                                                   have qq5 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v G) qq4 (Slot.ell s - Slot.ell t)) (@Iff.refl _) ell
                                                                                   let qq7 := HB.ell (Slot.I s)
                                                                                   have qq8 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => qq7) fun h =>
                                                                                     Tropic.Op.sub qq3 qq4 qq7) }) 2 (Tropic.Op.sub qq3 qq4 qq7) 7 rfl rfl
                                                                                   have qq9 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => qq7) fun h =>
                                                                                     Tropic.Op.sub qq3 qq4 qq7) }) 1 qq7 7 rfl rfl
                                                                                   have qq10 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => qq7) fun h =>
                                                                                     Tropic.Op.sub qq3 qq4 qq7) }) 0 qq4 7 rfl rfl
                                                                                   have qq11 := Tropic.Lin.radd _ _ _ _ qq8 _ _ qq9 _ _ qq10 (Tropic.Op.subRow qq3 qq4 qq7)
                                                                                   have qq12 := Tropic.Lin.ofZero _ _ true qq7 _ (Tropic.Lin.rzNeg _ _ _ qq11)
                                                                                   have qq15 := fun (qq13 : ¬Tropic.Good qq3 true false (Tropic.Op.sub qq3 qq4 qq7)) => @Iff.mp (qq7 < 1) _ (Tropic.Op.ltNot qq3 qq7 qq4) (Slot.ell_lt s)
                                                                                     (@Iff.mpr _ _ (@Tropic.Op.leSub qq3 qq4 qq7) (@Tropic.Step.sign_cover qq3 _ qq13))
                                                                                   have qq16 := Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq8 (byContradiction qq15)
                                                                                   have qq19 := fun (qq6 : ¬Tropic.Cmp qq3 (Tropic.Step.two qq3) qq7 qq4) => have qq17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq10 qq6) (Tropic.Pack.spot (Nat.pow 7 2)) qq16 :);
                                                                                     (Tropic.Lin.finish qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => qq7) fun h =>
                                                                                        Tropic.Op.sub qq3 qq4 qq7) }) true qq7 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro qq3 _ 1 qq7 7 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ qq12 _ qq17) 0 (@Tropic.checked qq3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq3 _ qq7) (@HB.ell_pos _)) :)
                                                                                   have qq22 := fun (qq20 : Tropic.Good qq3 false false qq7) => @Iff.mp (0 < qq7) (¬Tropic.Good qq3 true true qq7) (Tropic.Op.ltNot qq3
                                                                                     (Tropic.Step.zero qq3) qq7) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq3 qq7 true qq20)
                                                                                   have qq23 := Tropic.Mag.weak _ _ _ _ _ _ qq9 _ _ qq10 (byContradiction qq19) qq22 (Tropic.Mag.twoMark qq3 (Scale.v G))
                                                                                   have qq24 := Tropic.checked qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => qq4) (Tropic.fork qq3 1 (fun h => qq7) fun h =>
                                                                                     Tropic.Op.sub qq3 qq4 qq7) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                                   have qq26 := fun (qq1 : ¬Grow (Scale.v G) (Slot.ell s) 1) => have qq25 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _ qq9 qq1
                                                                                     (Tropic.Step.cmp_z _ _ _ _ qq5) _ qq23 qq24 :); (Tropic.Mag.finish _ _ qq25 :)
                                                                                   exact byContradiction qq26))
  rw [Slot.le_def,HB.subset]
  exact ⟨⟨⟨ia.trans ta.symm.le,tb.le.trans ja⟩,tt.le.trans ka⟩,by (set_option backward.isDefEq.respectTransparency false in
                                                                   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                   let qq5 := Slot.t t * Slot.ell t
                                                                   let qq6 := Tropic.Step.one qq4
                                                                   let qq7 := Scale.R.val (Scale.res G (Slot.mu t))
                                                                   let qq8 := Slot.mu t - qq7
                                                                   let qq9 := Scale.R.val (Scale.res G (Slot.mu s))
                                                                   let qq10 := Tropic.Op.sub qq4 qq7 qq9
                                                                   let qq11 := HB.ell (Slot.I s)
                                                                   let qq12 : (Tropic.Basis qq4) := { base := 17, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq4 1 (fun h =>
                                                                                                        qq6) fun h => qq5)) (Tropic.fork qq4 3 (fun h => Slot.t s * Slot.ell s) (Tropic.fork qq4 4 (fun h => qq8) fun h => qq10)))
                                                                                                        (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq9) (Tropic.fork qq4 7 (fun h => qq7) fun h => Slot.mu s - qq9)) (Tropic.fork qq4 9
                                                                     (fun h => Tropic.Op.sub qq4 qq6 qq11) (Tropic.fork qq4 10 (fun h => qq11) fun h => Slot.t s))) }
                                                                   have qq13 := Tropic.spot_intro qq4 qq12 0 (Slot.mu s - Slot.mu t) 17 rfl rfl
                                                                   have qq14 := Tropic.spot_intro qq4 qq12 3 (Slot.t s * Slot.ell s) 17 rfl rfl
                                                                   have qq15 := Tropic.Lin.radd _ _ _ _ qq13 _ _ (Tropic.spot_intro qq4 qq12 2 qq5 17 rfl rfl) _ _ qq14 (Tropic.Op.subRow qq4 (Slot.t s * Slot.ell s) qq5)
                                                                   have qq16 := Tropic.Lin.ofZero _ _ true qq5 _ (Tropic.Lin.rzNeg _ _ _ qq15)
                                                                   let qq18 := Tropic.Step.two qq4
                                                                   have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq12 4 qq8 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 7 qq7 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq4 qq12 2 qq5 17 rfl rfl) (Tropic.Op.subRow qq4 qq5 qq7)
                                                                   have qq23 := Tropic.Lin.rzPlus _ _ _ qq22 _ (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 _ _ (@Tropic.spot_intro qq4 qq12 8 _ 17 rfl rfl) qq9 _
                                                                     (@Tropic.spot_intro qq4 qq12 6 qq9 17 rfl rfl) _ _ qq14 (@Tropic.Op.subRow qq4 _ qq9)))
                                                                   have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 qq10 _ (Tropic.spot_intro qq4 qq12 5 qq10 17 rfl rfl) qq9 _
                                                                     (@Tropic.spot_intro qq4 qq12 6 qq9 17 rfl rfl) qq7 _ (@Tropic.spot_intro qq4 qq12 7 qq7 17 rfl rfl) (@Tropic.Op.subRow qq4 qq7 qq9)) _ qq15) _ qq23
                                                                   have qq30 := @Scale.R.gap G (Scale.res G (Slot.mu t)) (Scale.res G (Slot.mu s))
                                                                   let qq37 := Tropic.Step.zero qq4
                                                                   have qq38 := Tropic.Step.inv_good qq4 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true true
                                                                   have qq39 := Tropic.Step.inv_good qq4 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl false false
                                                                   have qq42 := fun (qq36 : Tropic.Good qq4 false false (HB.a (Slot.I s))) => have qq40 := (Tropic.Step.of_zero qq4 ((Slot.a s)⁻¹) true (Iff.mpr qq39 qq36) :);
                                                                     (@Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good qq4 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot qq4 qq37 (HB.a (Slot.I s))) (HB.a_pos (Slot.I s)) (Iff.mp qq38 qq40) :)
                                                                   have qq43 := Tropic.Step.cmp_link qq4 (Scale.v G) (HB.a (Slot.I s)) qq6 (@And.left _ _ hs) qq42
                                                                   have qq51 := Tropic.spot_intro qq4 qq12 8 (Slot.mu s - qq9) 17 rfl rfl
                                                                   have qq54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl)
                                                                   have qq55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq54)
                                                                   have qq56 := Tropic.spot_intro qq4 qq12 11 (Slot.t s) 17 rfl rfl
                                                                   have qq59 := fun (qq57 : Tropic.Good qq4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq4 true true (Slot.t s)) (Tropic.Op.ltNot qq4 qq37 (Slot.t s))
                                                                     (Slot.t_pos s) (Tropic.Step.of_zero qq4 (Slot.t s) true qq57)
                                                                   have qq62 := fun (qq60 : Tropic.Good qq4 false false qq11) => @Iff.mp (0 < qq11) (¬Tropic.Good qq4 true true qq11) (Tropic.Op.ltNot qq4 qq37 qq11) (HB.ell_pos (Slot.I s))
                                                                     (Tropic.Step.of_zero qq4 qq11 true qq60)
                                                                   have qq63 := Tropic.Step.prod_nz qq4 (Slot.t s) qq11 (Slot.t s * Slot.ell s) rfl qq59 qq62
                                                                   have qq64 := Tropic.Mag.ofMul _ _ _ _ qq56 _ _ (Tropic.spot_intro qq4 qq12 10 qq11 17 rfl rfl) _ _ qq14 rfl qq63
                                                                   have qq65 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq64
                                                                   have qq66 := Tropic.Mag.weak _ _ _ _ _ _ qq56 _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) (And.right (@And.right _ _ hs)) qq59 (Tropic.Mag.rootMark qq4 (Scale.v G))
                                                                   have qq68 := Tropic.Lin.ofZero _ _ true qq11 _ (@Tropic.Lin.rzNeg qq4 qq12 _ (@Tropic.Lin.radd qq4 qq12 _ _ (@Tropic.spot_intro qq4 qq12 9 _ 17 rfl rfl) qq11 _
                                                                     (Tropic.spot_intro qq4 qq12 10 qq11 17 rfl rfl) qq6 _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) (@Tropic.Op.subRow qq4 qq6 qq11)))
                                                                   have qq72 := fun (qq70 : ¬Tropic.Good qq4 true false (Tropic.Op.sub qq4 qq6 qq11)) => @Iff.mp (qq11 < 1) _ (Tropic.Op.ltNot qq4 qq11 qq6) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                     (@Tropic.Op.leSub qq4 qq6 qq11) (@Tropic.Step.sign_cover qq4 _ qq70))
                                                                   have qq73 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (@Tropic.spot_intro qq4 qq12 9 _ 17 rfl rfl) (byContradiction qq72)
                                                                   have qq76 := fun (qq67 : ¬Tropic.Cmp qq4 qq18 qq11 qq6) => have qq69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) qq67 :);
                                                                     have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) qq69 (Tropic.Pack.spot (Nat.pow 17 9)) qq73 :);
                                                                     (Tropic.Lin.finish qq4 qq12 true qq11 true (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.spot_intro qq4 qq12 10 qq11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Lin.plus _ _ _ _ _ qq68 _ qq74) 0
                                                                        (@Tropic.checked qq4 qq12 _ 17 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq4 qq37 qq11) (HB.ell_pos (Slot.I s))) :)
                                                                   have qq77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 10 qq11 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) (byContradiction qq76) qq62
                                                                     (Tropic.Mag.twoMark qq4 (Scale.v G))
                                                                   have qq78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq55 _ qq65) _ (Tropic.Mag.plus _ _ _ _ qq66 _ qq77)
                                                                   have qq80 := fun (qq53 : ¬Tropic.Cmp qq4 (Scale.v G) (Slot.t s * Slot.ell s) qq6) => have qq79 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) _ _ qq14 qq53 qq43 _ qq78 (@Tropic.checked qq4 qq12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq79 :)
                                                                   have qq81 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Slot.mu s)) (byContradiction qq80)
                                                                   have qq82 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq6 (Slot.mu s - qq9)) (@Iff.refl _) qq81
                                                                   have qq94 := Tropic.Mag.weak _ _ _ _ _ _ qq14 _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) (byContradiction qq80) qq63 (Tropic.Mag.rootMark qq4 (Scale.v G))
                                                                   have qq97 := fun (qq95 : Tropic.Good qq4 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good qq4 true true (Slot.t t)) (Tropic.Op.ltNot qq4 qq37 (Slot.t t))
                                                                     (Slot.t_pos t) (Tropic.Step.of_zero qq4 (Slot.t t) true qq95)
                                                                   let qq99 := HB.ell (Slot.I t)
                                                                   have qq101 := fun (qq98 : Tropic.Good qq4 false false qq99) => @Iff.mp (0 < qq99) (¬Tropic.Good qq4 true true qq99) (Tropic.Op.ltNot qq4 qq37 qq99) (HB.ell_pos (Slot.I t))
                                                                     (Tropic.Step.of_zero qq4 qq99 true qq98)
                                                                   have qq102 := Tropic.Step.prod_nz qq4 (Slot.t t) qq99 qq5 rfl qq97 qq101
                                                                   have qq111 := fun (qq109 : ¬Tropic.Good qq4 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good qq4 true true (Slot.t t)) (Tropic.Op.ltNot qq4 qq37 (Slot.t t))
                                                                     (Slot.t_pos t) (Tropic.Step.sign_cover _ _ qq109)
                                                                   have qq114 := fun (qq112 : ¬Tropic.Good qq4 true false qq99) => @Iff.mp (0 < qq99) (¬Tropic.Good qq4 true true qq99) (Tropic.Op.ltNot qq4 qq37 qq99) (HB.ell_pos (Slot.I t))
                                                                     (Tropic.Step.sign_cover _ _ qq112)
                                                                   have qq115 := Tropic.Step.prod_sign qq4 (Slot.t t) qq99 qq5 rfl false false (byContradiction qq111) (byContradiction qq114)
                                                                   have qq117 := fun (qq108 : Tropic.Good qq4 true true qq5) => Tropic.Step.prod_nz qq4 (Slot.t t) qq99 qq5 rfl qq97 qq101 (Tropic.Step.sign_zero _ _ qq115 qq108)
                                                                   have qq121 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq6 (Slot.mu s - Slot.mu t)) (@Iff.refl _) me
                                                                   have qq124 := Tropic.checked qq4 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                                                                   have qq126 := fun (qq1 : ¬Scale.res G (Slot.mu t) = Scale.res G (Slot.mu s)) => have qq28 := (fun (qq26 : Tropic.Good qq4 false false qq10) => qq1 (@Iff.mpr _ _
                                                                     (@RTrop.eq G _ _) (@Iff.mpr _ _ (@Tropic.Op.eqSub qq4 qq7 qq9) qq26)) :); have qq32 := (fun (qq31 : qq7 = qq9) => qq1 (@Iff.mpr _ _ (@RTrop.eq G _ _) qq31) :);
                                                                     have qq33 := (Tropic.Op.impApp _ _ qq30 (Iff.mpr (@Iff.refl _) qq32) :); have qq35 := (fun (qq29 : ¬Tropic.Cmp qq4 (Scale.v G) qq6 qq10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
                                                                     (qq7 - qq9)) (@Iff.refl _) qq33 (@Iff.mpr _ _ (@Iff.refl _) qq29) :); have qq44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro qq4 qq12 5 qq10 17 rfl rfl) (byContradiction qq35) qq43 (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq47 := (fun (qq25 : Tropic.Cmp qq4 qq18 qq10
                                                                     (Slot.mu s - Slot.mu t)) => have qq45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 5 qq10 17 rfl rfl) _ _ qq13 qq25 qq28 (Tropic.Mag.twoMark qq4
                                                                     (Scale.v G)) :); have qq46 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) me)
                                                                     (Tropic.Step.cmp_link _ _ _ _ qq25 qq28) _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq45) (@Tropic.checked qq4 qq12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq46 :) :);
                                                                     have qq48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq13 qq47 :); have qq49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq10 _ qq24) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 0))) qq48 :); have qq84 := (fun (qq52 : Tropic.Cmp qq4 qq18 qq10 (Slot.mu s - qq9)) => have qq83 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq51 _ _
                                                                     (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) qq82 (Tropic.Step.cmp_link _ _ _ _ qq52 qq28) _ (@Tropic.Mag.plus qq4 qq12 _ _ qq44 _
                                                                     (@Tropic.Mag.weak qq4 qq12 _ qq18 qq10 _ (Tropic.spot_intro qq4 qq12 5 qq10 17 rfl rfl) _ _ qq51 qq52 qq28 (Tropic.Mag.twoMark qq4 (Scale.v G))))
                                                                     (@Tropic.checked qq4 qq12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq83 :) :); have qq85 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq51 qq84 :); have qq88 := (fun
                                                                     (qq21 : ¬Tropic.Cmp qq4 qq18 qq10 qq8) => have qq50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq12 4 qq8 17 rfl rfl) qq21 :);
                                                                     have qq86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) qq50 (Tropic.Pack.spot (Nat.pow 17 8)) qq85 :);
                                                                     (Tropic.Lin.finish qq4 qq12 false qq10 false (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro qq4 qq12 5 qq10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 7)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
                                                                     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Lin.plus _ _ _ _ _ qq49 _ qq86) 0 (@Tropic.checked qq4 qq12 _ 17 rfl rfl) qq28 :) :);
                                                                     have qq89 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq88) qq28 :); have qq91 := (fun (qq20 : ¬Tropic.Cmp qq4 (Scale.v G) qq6 qq8) =>
                                                                     have qq90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 4 qq8 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) qq20 qq89 _
                                                                     (@Tropic.Mag.plus qq4 qq12 _ _ qq44 _ (@Tropic.Mag.weak qq4 qq12 _ qq18 qq10 _ (Tropic.spot_intro qq4 qq12 5 qq10 17 rfl rfl) qq8 _
                                                                     (Tropic.spot_intro qq4 qq12 4 qq8 17 rfl rfl) (byContradiction qq88) qq28 (Tropic.Mag.twoMark qq4 (Scale.v G)))) (@Tropic.checked qq4 qq12 _ 17 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ qq90 :) :); have qq93 := (fun (qq19 : Tropic.Cmp qq4 (Scale.v G) qq5 qq6) => @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq6 qq8) (@Iff.refl _)
                                                                     (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) qq19) (byContradiction qq91) :); have qq105 := (fun (qq17 : Tropic.Cmp qq4 qq18 qq5 (Slot.t s * Slot.ell s)) =>
                                                                     have qq103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 2 qq5 17 rfl rfl) _ _ qq14 qq17 qq102 (Tropic.Mag.twoMark qq4 (Scale.v G)) :);
                                                                     have qq104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 2 qq5 17 rfl rfl) qq93 qq43 _
                                                                     (Tropic.Mag.plus _ _ _ _ qq94 _ qq103) (@Tropic.checked qq4 qq12 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq104 :) :);
                                                                     have qq106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq14 qq105 :); have qq119 := (fun (qq2 : ¬Tropic.Promo qq4 false qq5 (Slot.mu s - Slot.mu t)) =>
                                                                     have qq107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) qq106 (Tropic.Pack.spot (Nat.pow 17 0))
                                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq13 qq2) :); (Tropic.Lin.finish qq4 qq12 true qq5 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro qq4 _ 2 qq5 17 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                     (Tropic.Lin.plus _ _ _ _ _ qq16 _ qq107) 0 (@Tropic.checked qq4 qq12 _ 17 rfl rfl) qq117 :) :); have qq120 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction qq119) :);
                                                                     have qq122 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq12 2 qq5 17 rfl rfl) qq93 qq43 :);
                                                                     have qq123 := (Tropic.Mag.weak _ _ _ qq18 _ _ (Tropic.spot_intro qq4 qq12 2 qq5 17 rfl rfl) _ _ qq13 qq120 qq102 (Tropic.Mag.twoMark qq4 (Scale.v G)) :);
                                                                     have qq125 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (Tropic.spot_intro qq4 qq12 1 qq6 17 rfl rfl) qq121 (Tropic.Step.cmp_link _ qq18 _ _ qq120 qq102) _
                                                                     (Tropic.Mag.plus _ _ _ _ qq122 _ qq123) qq124 :); (Tropic.Mag.finish _ _ qq125 :)
                                                                   exact byContradiction qq126)⟩

end Bench

lemma Params.Extra.inner {z : Params} {s t} (hs : z.Extra s) (e : t ≤ s) : z.Extra t := by
  rw [Slot.le_def,HB.subset] at e
  exact ⟨e.2.trans hs.1,(inv_anti₀ s.a_pos e.1.1).trans hs.2.1,e.1.2.trans hs.2.2⟩

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}
variable [Pages z] [PlusPage z]

/-- Restriction identifies slot cuts. -/
lemma inner_res (h : m.Full U) (hs : z.Extra s)
    (e : t ≤ s) (eq : z.G.res t.mu = z.G.res s.mu) (ht : m.Hear U t) :
    (z.res s t).Injective ∧ (z.res s t).image (m.reach U s.mu) = m.reach U t.mu := by
  have g := hs.inner e
  have surj : (z.res s t).Surjective := by
    have id := z.plus_res hs e (m.matinee g)
    rw [z.plus_ev_self g] at id
    intro _ y
    refine ⟨z.ev s t.mu y,?_⟩
    rw [← Hom.comp_apply,id,Hom.id_apply]
  have inj : (z.res s t).Injective := by
    rw [Hom.injective_iff_dim_le_rank,z.dim_V_mass (m.matinee hs), ← eq,
      ← z.dim_V_mass (m.matinee g)]
    exact Hom.surjective_iff_dim_le_rank.mp surj
  refine ⟨inj,Sub.eq_of_le_of_dim_ge ?_ ?_⟩
  · have a := z.plus_res hs e (m.matinee hs)
    rw [z.plus_ev_self hs,Hom.comp_id] at a
    rw [a]; exact ht.low h g (m.matinee hs) (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Tropic.Op.sub q4 (Slot.t s * Slot.ell s) q2
                                                 let q6 := Tropic.Step.one q4
                                                 let q7 := Slot.mu s + 1
                                                 let q8 := Tropic.Op.sub q4 q7 q2
                                                 let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => Slot.t s * Slot.ell s)) (Tropic.fork q4 3
                                                   (fun h => q6) (Tropic.fork q4 4 (fun h => q7) fun h => q8)) }
                                                 have q10 := Tropic.spot_intro q4 q9 2 (Slot.t s * Slot.ell s) 13 rfl rfl
                                                 have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q7 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                 have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q7 13 rfl rfl)
                                                   (Tropic.Op.subRow q4 q7 q2)
                                                 have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _ q10 (Tropic.Op.subRow q4 (Slot.t s * Slot.ell s) q2)
                                                 have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                                 have q20 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q7 q2) (Params.Extra.ports hs)
                                                 have q21 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) q20
                                                 have q25 := fun (q1 : ¬Slot.mu s ≤ q2) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 q5 q16)) :);
                                                   have q19 := (Tropic.Lin.ofGood q4 q9 true q6 false q5 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q9 0 q5 13 rfl rfl) (Classical.byContradiction q18) :);
                                                   have q22 := (Tropic.Lin.plus q4 q9 true q6 (Tropic.Pack.spot (Nat.pow 13 0)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q22 :); (Tropic.Lin.finish q4 q9 true q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                                                                      (Tropic.Pack.spot (Nat.pow 13 5))))) q23 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                 exact Classical.byContradiction q25))
  · rw [inj.dim_image,h.length (m.matinee g),h.length (m.matinee hs),eq]

/-- Slot stability target. -/
def Tuned (m : Marquee z) (U : (z.V 1).Sub) (s : Slot) :=
  m.Hear U s ∧ (z.Live s → ∀ A, z.CheapB A →
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu)

set_option maxHeartbeats 4000000 in
/-- Transport stability from mesh slot. -/
lemma tune (h : m.Full U) (hs : z.Extra s)
    {n : ℕˢ} (g : 1 ≺ₐ[z.G.v] (n:ℝˢ))
    (tune : ∀ r : Bench.Row n, z.Extra (Bench.chair r) → m.Tuned U (Bench.chair r)) :
    m.Tuned U s := by
  by_cases w : z.G.res s.mu = 0
  · have e : m.reach U s.mu = ⊤ := by
      apply Sub.eq_of_le_of_dim_ge le_top
      rw [Sub.dim_top,z.dim_V_mass (m.matinee hs),w,mul_zero]
      exact Sub.dim_nonneg _
    constructor
    · unfold Hear; rw [e]; exact le_top
    · intro _ _ _; rw [e]; exact le_top
  obtain ⟨r,e,eq⟩ := Bench.inside z.G g (by obtain ⟨_,_,_⟩ := hs; (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1 qi2 qi3
                                                                   let q2 := z.toParams
                                                                   let q3 := q2.toSettings
                                                                   let q4 := q3.G
                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                   let q8 := Scale.v q4
                                                                   let q9 := Tropic.Step.one q7
                                                                   let q11 := HB.a (Slot.I s)
                                                                   let q12 := Scale.v (Params.d q2)
                                                                   let q13 := q3.bar
                                                                   have q14 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q13 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                                   let q15 := Scale.v q3.r
                                                                   have q16 := Tropic.Step.cmp_link q7 q15 q13 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                   let q17 := Params.slotCap q2
                                                                   let q18 := Params.floorWide q2
                                                                   let q19 := Scale.v q3.h
                                                                   let q20 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q17) q18) q12) q15) q19
                                                                   have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q20)
                                                                   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                                                   have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                                                                   let q24 := Params.loft q2
                                                                   let q25 := Scale.v (Params.bigger q2)
                                                                   let q26 := (Slot.a s)⁻¹
                                                                   let q27 := q13 ^ 2
                                                                   let q28 := Tropic.Op.sub q7 q26 q27
                                                                   let q29 := Tropic.Op.sub q7 (HB.b (Slot.I s)) q17
                                                                   let q30 := Tropic.Op.sub q7 (Slot.t s) q24
                                                                   let q31 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h =>
                                                                                                      Slot.t s) fun h => Tropic.Step.cost q7 q24)) (Tropic.fork q7 3 (fun h => q24) (Tropic.fork q7 4 (fun h => q25) fun h =>
                                                                                                      Tropic.Step.cost q7 q25))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q13) (Tropic.fork q7 7 (fun h => q19) fun h =>
                                                                                                      Tropic.Step.cost q7 q19)) (Tropic.fork q7 9 (fun h => q8) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q8) fun h => q28))))
                                                                                                      (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q27) (Tropic.fork q7 13 (fun h => q26) fun h => q11))
                                                                     (Tropic.fork q7 15 (fun h => Tropic.Step.cost q7 q17) (Tropic.fork q7 16 (fun h => q17) fun h => q18))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h =>
                                                                     Tropic.Step.cost q7 q18) (Tropic.fork q7 19 (fun h => q12) fun h => Tropic.Step.cost q7 q12)) (Tropic.fork q7 22 (Tropic.fork q7 21 (fun h => q29) fun h => HB.b
                                                                     (Slot.I s)) (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 (HB.b (Slot.I s)) q11) fun h => q30)))) }
                                                                   have q32 := Tropic.spot_intro q7 q31 15 (Tropic.Step.cost q7 q17) 13 rfl rfl
                                                                   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 13 rfl rfl))) _
                                                                     (Tropic.Mag.marked _ _ _ _ _ q32 q23)
                                                                   let q34 := Scale.v q3.u
                                                                   have q35 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q17 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                   let q36 := Tropic.Step.two q7
                                                                   have q37 := Tropic.Mag.weak q7 q31 q20 q36 q17 (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.spot_intro q7 q31 16 q17 13 rfl rfl) (Tropic.Step.cost q7 q17) (Tropic.Pack.spot
                                                                     (Nat.pow 13 15)) q32 (Tropic.Step.cost_lb q7 q17) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q7 q20)
                                                                   have q39 := Tropic.spot_intro q7 q31 22 (HB.b (Slot.I s)) 13 rfl rfl
                                                                   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q31 21 q29 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 16 q17 13 rfl rfl) _ _ q39 (Tropic.Op.subRow q7 (HB.b
                                                                     (Slot.I s)) q17)
                                                                   have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 23 _ 13 rfl rfl) q11 _
                                                                     (Tropic.spot_intro q7 q31 14 q11 13 rfl rfl) _ _ q39 (@Tropic.Op.subRow q7 _ q11)))
                                                                   have q44 := @Iff.mp _ (Tropic.Good q7 true true q29) (Tropic.Op.leSub q7 (HB.b (Slot.I s)) q17) qi3
                                                                   have q45 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q31 21 q29 13 rfl rfl) q44
                                                                   have q48 := fun (q46 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I s)) q11)) => Iff.mp (Tropic.Op.ltNot q7 q11 (HB.b (Slot.I s))) (HB.lt (Slot.I s))
                                                                     (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q11) (@Tropic.Step.sign_cover q7 _ q46))
                                                                   have q49 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q31 23 _ 13 rfl rfl) (Classical.byContradiction q48)
                                                                   have q50 := Tropic.Lin.plus q7 q31 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21))) q45 (Tropic.Pack.spot (Nat.pow 13 23)) q49
                                                                   have q52 := fun (q38 : ¬Tropic.Promo q7 true q11 q17) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 16 q17 13 rfl rfl) q38 :);
                                                                     have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 16))) q42 :);
                                                                     (Tropic.Lin.finish q7 q31 true q11 true (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.spot_intro q7 q31 14 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 21)) (Tropic.Pack.spot (Nat.pow 13 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 13 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 23)) (Tropic.Pack.spot (Nat.pow 13 14))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 13 22)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 21)))
                                                                        (Tropic.Pack.spot (Nat.pow 13 23)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q50) 0 (@Tropic.checked q7 q31 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q11)
                                                                     (@HB.a_pos _)) :)
                                                                   have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                                   let q55 := Tropic.Step.zero q7
                                                                   have q59 := fun (q54 : Tropic.Good q7 false false q11) => have q56 := (Iff.mpr (Tropic.Step.inv_good q7 q11 q26 rfl false false) q54 :); have q57 := (Iff.mp
                                                                     (Tropic.Step.inv_good q7 q11 q26 rfl true true) (Tropic.Step.of_zero q7 q26 true q56) :);
                                                                     (@Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q55 q11) (HB.a_pos (Slot.I s)) q57 :)
                                                                   have q60 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 14 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 16 q17 13 rfl rfl) q53 q59 (Tropic.Mag.twoMark q7 q20)
                                                                   have q61 := Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q37 _ q60)
                                                                   have q63 := @Iff.mp _ (¬Tropic.Cmp q7 q17 q18 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                   have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl)
                                                                   have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 18 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q20 _ q18 q22)
                                                                   have q66 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q18 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                   have q67 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 17 q18 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 18 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q18)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q7 q20)
                                                                   have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q64) _ (Tropic.Mag.plus _ _ _ _ q65 _ q67)
                                                                   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 17 q18 13 rfl rfl) q63 q16 _ q68
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q70 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q12 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                   have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 20 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q20 _ q12 (Tropic.Mag.leftMark _ _ _ _ q21))
                                                                   have q72 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q12 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                   have q73 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 19 q12 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 20 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q12)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q7 q20)
                                                                   have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q64) _ (Tropic.Mag.plus _ _ _ _ q71 _ q73)
                                                                   have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 19 q12 13 rfl rfl) q70 q16 _ q74
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                     (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q7 q20 _ q15 q21)
                                                                   have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q13 13 rfl rfl) q14 q16 _ q77
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q79 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 8 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q20 _ q19 (Tropic.Mag.rootMark q7 q20))
                                                                   have q80 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q19 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                                   have q81 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 7 q19 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 8 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q19)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q20)
                                                                   have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q64) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
                                                                   have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q19 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@Settings.on_h q3))) q16 _ q82 (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q85 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                                                                   have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 10 _ 13 rfl rfl) q85
                                                                   have q87 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                                   have q88 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 9 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 10 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q8)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q7 q20)
                                                                   have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q64) _ (Tropic.Mag.plus _ _ _ _ q86 _ q88)
                                                                   have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.left _ _ (@Settings.on_h q3))) q16 _ q89 (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q92 := fun (q10 : ¬Tropic.Cmp q7 q8 q11 q9) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q9 13 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 _ 14 q11 13 rfl rfl) q10 q16 _ q61 (@Tropic.checked q7 q31 _ 13 rfl rfl) :); have q76 := (Tropic.Mag.joinOut _ _ _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q62 q69) q75 :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q78) q83 :);
                                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q90) :)
                                                                   let q94 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q15) q19
                                                                   have q95 := Tropic.Mag.ofUnit _ _ q94 _ (Tropic.Mag.negUnit _ _ _ q64)
                                                                   have q96 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q31 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 12 q27 13 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                   have q97 := Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.ofUnit _ _ q94 _ q96)
                                                                   have q98 := Tropic.Mag.leftMark q7 q94 (Tropic.Mag.join q7 q8 q15) q19 (Tropic.Mag.rootMark q7 q94)
                                                                   have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) (And.right (Settings.on_r q3))
                                                                     (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q98)
                                                                   have q102 := @Iff.mp _ (Tropic.Good q7 true true q28) (Tropic.Op.leSub q7 q26 q27) qi2
                                                                   have q103 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q7 q31 11 q28 13 rfl rfl) q102
                                                                   have q108 := fun (q106 : Tropic.Good q7 true true q26) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q55 q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                     (Tropic.Step.inv_good q7 q11 q26 rfl true true) q106)
                                                                   have q110 := fun (q100 : ¬Tropic.Cmp q7 q36 q26 q27) => have q101 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 12 q27 13 rfl rfl) q100 :);
                                                                     have q104 := (Tropic.Lin.plus q7 q31 true q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))) q103 :);
                                                                     have q105 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q26 _ (@Tropic.Lin.radd q7 q31 q28 _ (@Tropic.spot_intro q7 q31 11 q28 13 rfl rfl) q27 _
                                                                     (Tropic.spot_intro q7 q31 12 q27 13 rfl rfl) q26 _ (Tropic.spot_intro q7 q31 13 q26 13 rfl rfl) (@Tropic.Op.subRow q7 q26 q27))) _ q104 :);
                                                                     (Tropic.Lin.finish q7 q31 true q26 true (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.spot_intro q7 q31 13 q26 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) q105 0 (@Tropic.checked q7 q31 _ 13 rfl rfl) q108 :)
                                                                   have q113 := fun (q111 : Tropic.Good q7 false false q26) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q55 q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                     (Tropic.Step.inv_good q7 q11 q26 rfl true true) (@Tropic.Step.of_zero q7 q26 _ q111))
                                                                   have q114 := Tropic.Mag.weak q7 q31 q94 q36 q26 (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.spot_intro q7 q31 13 q26 13 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 13 12))
                                                                     (Tropic.spot_intro q7 q31 12 q27 13 rfl rfl) (Classical.byContradiction q110) q113 (Tropic.Mag.twoMark q7 q94)
                                                                   have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 2) _ q114
                                                                   have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q94 _ q64) _ (@Tropic.Mag.plus q7 q31 q94 _ (@Tropic.Mag.marked q7 q31 q94 q19 _
                                                                     (@Tropic.spot_intro q7 q31 8 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q94 _ q19 (Tropic.Mag.rootMark q7 q94))) _ (@Tropic.Mag.weak q7 q31 q94 q36 q19 _
                                                                     (Tropic.spot_intro q7 q31 7 q19 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 8 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                                     (Tropic.Mag.twoMark q7 q94)))
                                                                   have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q19 13 rfl rfl) q80 q16 _ q117
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q94 _ q64) _ (@Tropic.Mag.plus q7 q31 q94 _ (@Tropic.Mag.marked q7 q31 q94 q8 _
                                                                     (@Tropic.spot_intro q7 q31 10 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 q94 q8 q15 q98)) _ (@Tropic.Mag.weak q7 q31 q94 q36 q8 _
                                                                     (Tropic.spot_intro q7 q31 9 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 10 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q87)
                                                                     (Tropic.Mag.twoMark q7 q94)))
                                                                   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 q8 13 rfl rfl) q87 q16 _ q119
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q122 := fun (q93 : ¬Tropic.Cmp q7 q8 q26 q9) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q31 13 q26 13 rfl rfl) q93 q16 _ (Tropic.Mag.plus _ _ _ _ q97 _ q115) (@Tropic.checked q7 q31 _ 13 rfl rfl) :);
                                                                     have q121 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q118) q120 :); (Tropic.Mag.finish _ _ q121 :)
                                                                   let q126 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q24) q25) q15) q19
                                                                   have q127 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q126)
                                                                   have q128 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q127)
                                                                   have q129 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 2 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q128)
                                                                   have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 _ _ q64) _ q129
                                                                   let q131 := Scale.v (Params.basic q2)
                                                                   have q132 := @Iff.mp _ (¬Tropic.Cmp q7 q131 q24 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
                                                                   have q133 := Tropic.spot_intro q7 q31 2 (Tropic.Step.cost q7 q24) 13 rfl rfl
                                                                   have q134 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 3 q24 13 rfl rfl) _ _ q133 (Tropic.Step.cost_lb q7 q24) (Tropic.Step.cmp_z _ _ _ _ q132)
                                                                     (Tropic.Mag.twoMark q7 q126)
                                                                   have q137 := @Iff.mp _ (Tropic.Good q7 true true q30) (Tropic.Op.leSub q7 (Slot.t s) q24) qi1
                                                                   have q138 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q31 24 q30 13 rfl rfl) q137
                                                                   have q142 := fun (q135 : ¬Tropic.Promo q7 true (Slot.t s) q24) => have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 3 q24 13 rfl rfl) q135 :);
                                                                     have q139 := (Tropic.Lin.plus q7 q31 true (Slot.t s) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q136 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 13 24))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ _ _ (@Tropic.Lin.radd q7 q31 q30 _
                                                                     (@Tropic.spot_intro q7 q31 24 q30 13 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 3 q24 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 1 (Slot.t s) 13 rfl rfl)
                                                                     (@Tropic.Op.subRow q7 _ q24))) _ q139 :); (Tropic.Lin.finish q7 q31 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q7 q31 1
                                                                                                                  (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 24))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 24))))) q140 0
                                                                                                                  (@Tropic.checked q7 q31 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q55 _) (@Slot.t_pos s)) :)
                                                                   have q143 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q142)
                                                                   have q146 := fun (q144 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q55 (Slot.t s))
                                                                     (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q144)
                                                                   have q147 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 1 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 3 q24 13 rfl rfl) q143 q146
                                                                     (Tropic.Mag.twoMark q7 q126)
                                                                   have q148 := Tropic.Mag.plus _ _ _ _ q130 _ (Tropic.Mag.plus _ _ _ _ q134 _ q147)
                                                                   have q150 := @Iff.mp _ (¬Tropic.Cmp q7 q24 q25 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps q2)))
                                                                   have q151 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q31 5 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q126 _ q25 (Tropic.Mag.leftMark _ _ _ _ q127))
                                                                   have q152 := @Iff.mp _ (¬Tropic.Cmp q7 q131 q25 q9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger q2))
                                                                   have q153 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q7 q31 4 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 5 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q25)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q152) (Tropic.Mag.twoMark q7 q126)
                                                                   have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q126 _ q64) _ (Tropic.Mag.plus _ _ _ _ q151 _ q153)
                                                                   have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 4 q25 13 rfl rfl) q150 q16 _ q154
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q156 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 6 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) (And.right (Settings.on_r q3))
                                                                     (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q7 q126 _ q15 q127)
                                                                   have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 6 q13 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@Params.gaps_bigger q2))) q16 _ q156 (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q126 _ q64) _ (@Tropic.Mag.plus q7 q31 q126 _ (@Tropic.Mag.marked q7 q31 q126 q19 _
                                                                     (@Tropic.spot_intro q7 q31 8 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q126 _ q19 (Tropic.Mag.rootMark q7 q126))) _ (@Tropic.Mag.weak q7 q31 q126 q36 q19 _
                                                                     (Tropic.spot_intro q7 q31 7 q19 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 8 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                                     (Tropic.Mag.twoMark q7 q126)))
                                                                   have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 7 q19 13 rfl rfl) q80 q16 _ q159
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q126 _ q64) _ (@Tropic.Mag.plus q7 q31 q126 _ (@Tropic.Mag.marked q7 q31 q126 q8 _
                                                                     (@Tropic.spot_intro q7 q31 10 _ 13 rfl rfl) (@Tropic.Mag.leftMark q7 q126 q8 q24 q128)) _ (@Tropic.Mag.weak q7 q31 q126 q36 q8 _
                                                                     (Tropic.spot_intro q7 q31 9 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 10 _ 13 rfl rfl) (Tropic.Step.cost_lb q7 q8) (Tropic.Step.cmp_z _ _ _ _ q87)
                                                                     (Tropic.Mag.twoMark q7 q126)))
                                                                   have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 q8 13 rfl rfl) q87 q16 _ q161
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl)
                                                                   have q164 := fun (q1 : ¬Slot.Mod q4 s) => have q125 := (fun (q5 : Tropic.Cmp q7 q8 (Slot.t s) q9) => have q123 := (@And.intro (Scale.Mod q4 q26) (Scale.Mod q4 (Slot.t s))
                                                                     (Classical.byContradiction q122) q5 :); have q124 := (@And.intro (Scale.Mod q4 (Slot.a s)) _ (Classical.byContradiction q92) q123 :); (q1 q124 :) :);
                                                                     have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q125 q16 _ q148
                                                                     (@Tropic.checked q7 q31 _ 13 rfl rfl) :); have q158 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q149 q155) q157 :); have q163 := (Tropic.Mag.joinOut _ _ _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q158 q160) q162 :); (Tropic.Mag.finish _ _ q163 :)
                                                                   exact Classical.byContradiction q164)) w
  have k := tune r (hs.inner e)
  obtain ⟨inj,im⟩ := inner_res h hs e eq k.1
  constructor
  · unfold Hear
    rw [← Sub.leak_eq_zero,← inj.leak_image,im,← Hom.image_comp,z.plus_res hs e m.stage,
      Sub.leak_eq_zero]
    exact k.1
  · intro l A c
    rw [← Sub.leak_eq_zero,← inj.leak_image,← Hom.image_comp,z.res_br l e c,
      Hom.image_comp,im,Sub.leak_eq_zero]
    exact k.2 (l.mono e) A c

end Marquee
end OAI.NumberTheory.RankCircuits.Square
