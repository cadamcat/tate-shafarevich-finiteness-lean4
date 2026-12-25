-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Activation.Bandwidth
import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/- Modified from ShaFiniteness.Activation.Bandwidth; see also credits in ShaFiniteness. -/

/-!
# Two bounds using translation bandwidth

The relative rank of the discarded rows is at most 21/L², and
on the entire band the offset varies (one-sided) by at most 1/L.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Growth Pas Op EC ParamV

variable {u : ParamV} {D : ActDataV u} {s : ℝ}

lemma band_leV (u : ParamV) {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) :
    (band n s : ℝˢ) ≤ std (21 / u.L ^ 2) * (u.k n s : ℝˢ) := by
  exact band_le u.base hn hs

section

variable {S : Obj.{0}} [HIdx S] {k : ℕˢ}
    (p : HP S (HFin k)) (h : ℕˢ)
    {K G : Type} [Field K] [Group G]

private lemma high_rankV [Nonempty S] {r : ℝ} (hr : 0 ≤ r)
    (hk : (h:ℝˢ) ≤ std r * k) :
    (mask (highRows p h) : Op S K G).rank ≤ r := by
  rw [highRows, ← inflate_mask, rank_inflate]
  refine ((rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  rw [rawRank_mask, hcard_hFin]
  (suffices q0 : ∀ (x14 : ℕ), ∀ {x15 : ℕ}, (Nat.cast x14 ≤ r * Nat.cast x15) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (Nat.cast
     (Nat.card { i : Fin x15 // (fun (x : Fin x15) => x.val < x14) i }) / Nat.cast x15) r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := fixed ℝ
      have q10 := @instMulHy._proof_1 ℝ Real.instMul (std r) (hnatCast k)
      have q19 := @highRows._proof_1 k h
      let q20 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Prop) (fun ρ x => x.val < ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty k) h) (IPred (HFin k)) q19
      let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (HFin k)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) q20
      have q38 := fun (q22 : ShelfModel.Stage) => have q36 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q22 (HFin k) q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ q23
        (@Transfer.Prog.models_empty q22) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q25 (@Transfer.tr_std q22 Type Prop) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q34 := (fun (q28 : Reidx q22) (q29 : (i : ShelfModel.Sample) → q23 (q28.run i) → Prop) (q30 : Rep q28.stage q20 q29) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Prop) (IPred (HFin k)) _ q20 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) _ (fixed ℕ) _ q32 (@Transfer.tr_std q28.stage Type ℕ) :);
        (Transfer.doneBase q28.stage _ q33 :) :); (Transfer.discharge _ _ (IPred (HFin k)) _ _ q27 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 (Type 1) Type) q36 :)
      have q39 := Transfer.doneClose _ _ q38
      let q40 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ℕ) (fun ρ => Nat.card { i // ρ.2 i }) q21 (fixed ℕ) q39
      let q41 : (Hy ℝ) := hnatCast q40
      have q42 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q41 (hnatCast k)
      have q62 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (std r) _ (fun i => r) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ r) :); have q60 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 h q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ h _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast h) _ q6 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast h) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q58 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast k) _ (fun i => Nat.cast (q4 i)) q11 q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (std r * hnatCast k) _ (fun i => r * Nat.cast (q4 i)) q9
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q14) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q57 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), Nat.cast (q2
        (q17.run i)) ≤ r * Nat.cast (q4 (q17.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q5 q17) :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q4 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Prop) (IPred (HFin k)) _ q20 _ (fun i x => x.val < q2 (q17.run i)) q45 (@Transfer.Prog.rep_read _ _ _ _ _ _ q19 _
        (@Transfer.Prog.models_push _ _ _ _ _ h _ _ q43 (@Rep.reidx q1 _ _ h q2 q3 q17))) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun (i : ShelfModel.Sample) =>
        Nat.card { i_1 : Fin (q4 (q17.run i)) // i_1.val < q2 (q17.run i) }) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q40) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q41 _ (fun (i : ShelfModel.Sample) => Nat.cast (Nat.card { i_1 : Fin (q4 (q17.run i)) // i_1.val < q2 (q17.run i) }))
        (@Transfer.Prog.models_empty q17.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q43 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast k) _ (fun i =>
        Nat.cast (q4 (q17.run i))) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (q41 / hnatCast k) _ (fun (i : ShelfModel.Sample) => Nat.cast
        (Nat.card { i_1 : Fin (q4 (q17.run i)) // i_1.val < q2 (q17.run i) }) / Nat.cast (q4 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q51) :); have q53 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q8 _ (std r) _ (fun i => r) q52 (@Transfer.tr_std q17.stage ℝ r) :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q56 := (Transfer.finish _ _ q54 (fun (q55 : ShelfModel.Sample) =>
        q0 _ (q18 q55)) :); (Transfer.doneBase q17.stage _ q56 :) :); (Transfer.dischargeProof _ _ _ hk _ q16 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q60 :)
      exact Transfer.doneClose _ _ q62); clear k p h high_rankV hk; intro h k hk)
  refine div_le_of_le_mul₀ (by positivity) hr (le_trans ?_ hk)
  exact_mod_cast show (Nat.card {x : Fin k // x.val < h}) ≤ h by
    simpa using Nat.card_le_card_of_injective
      (fun x : {x : Fin k // x.val < h} => (⟨x.val.val, x.property⟩ : Fin h))
      (fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val h) e)))

end

variable (W : WorkshopV D s)

lemma WorkshopV.high_rank :
    (mask (highRows W.probe (band D.n s)) : D.script.R).rank ≤ 21 / u.L ^ 2 :=
  Jets.high_rankV _ _ (by positivity) (band_leV u (Fits.large D.S) W.pos)

variable {N : ℕ} [NeZero N]

private lemma bucket_boundV {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (r0*d + r0/N) := by
  have hk := Fin.pos x
  have hr : 0 < r0 := by norm_num [r0,C0]
  have : -(r0 * y.val / k) ≤ -(r0 * x.val / k) + r0*d := by field_simp; linarith
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]

lemma WorkshopV.band_tilt (fine : u.P ^ (100*A) ≤ N) {x y : D.S}
    (h : hval (W.probe x) ≤ hval (W.probe y) + band D.n s) :
    let b := W.label N
    (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin N)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => tilt N ((delta% (delta% (delta% ρ.1).1).2)
       (delta% (delta% ρ.1).2)) ≤ tilt N ((delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) + 1 / L u) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin N)) × (delta% (delta% ρ.1).2)) (fun ρ =>
      (delta% (delta% (delta% ρ.1).1).2)) D.S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin N)) (fun ρ => (delta% (delta% ρ.1).2)) D.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Fin N)
      (Arr D.S (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.toSpectator.1)) (label W N)) y) x)) := by
  have bh := band_leV u (Fits.large D.S (n := D.n)) W.pos
  have c : r0 * (21 / u.L ^ 2) + r0 / N ≤ 1 / u.L := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
                                                         let q3 := r0 * (21 / L u ^ 2) + r0 / Nat.cast N
                                                         let q4 : ℝ := Nat.cast (Param.r u.base)
                                                         let q5 := Real.log q4
                                                         have q14 := fun (q6 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q7 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q9 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                           (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q6 :); have q10 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                           (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                           (@HeckeWeil.Money.payLeaf 0 48045692 _))) q7 :); have q13 := (fun (q8 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q11 := (HeckeWeil.Money.stepTL _ _ _ q10
                                                           (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q8) :);
                                                           (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q9 q11) :) :); (HeckeWeil.Money.refuteLe _ _ q13 :)
                                                         have q15 := HeckeWeil.Money.protectCut _ q14 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                         have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                           (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                           (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                         have q18 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q17
                                                         have q19 := HeckeWeil.Money.NormLemma.tr _ _ _ q18 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                         have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q19
                                                         let q21 : ℝ := Nat.cast u.base.t
                                                         have q22 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q20) (HeckeWeil.Money.NormLemma.rr q21)
                                                         have q23 := HeckeWeil.Money.Translate.yes _ _ q22 (Param.t_big u.base)
                                                         have q24 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q23
                                                         let q26 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q21)
                                                         let q27 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q21
                                                         have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q26) _ (HeckeWeil.Money.payLeaf 0 1 q27)
                                                         have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q30
                                                         have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q27) _ (HeckeWeil.Money.payLeaf 1 1 q26)
                                                         have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q32
                                                         have q38 := fun (q25 : q26 = q27) (q28 : q26 ≤ q5) => have q34 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q33 (HeckeWeil.Money.flipEq _ _ q25) :); have q37 := (fun (q29 : q5 < q27) =>
                                                           have q35 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q26 q5 q33 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q28)
                                                           (@HeckeWeil.Money.payLt 0 _ _ _ q5 q27 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q31 q29) :); (HeckeWeil.Money.crash _
                                                           (HeckeWeil.Money.stepLT _ _ _ q34 q35) :) :); (HeckeWeil.Money.refuteLt _ _ q37 :)
                                                         have q39 := HeckeWeil.Money.NormLemma.ticomm q21 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q40 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have q41 := HeckeWeil.Money.DB.rpPos _ q21 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                         have q42 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q21 q21 (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q21)))
                                                         have q43 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q42
                                                         have q44 := HeckeWeil.Money.Translate.yes _ _ q43 (Param.r_eq u.base)
                                                         have q45 := HeckeWeil.Money.DB.logPosLe _ _ q41 (HeckeWeil.Money.flipEq _ _ q44)
                                                         have q46 := HeckeWeil.Money.protectCut _ q38 (HeckeWeil.Money.DB.rpLog _ _ _ q39 q40) q45
                                                         have q47 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q15 q24) q46
                                                         let q49 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
                                                         have q53 := fun (q48 : q49 ≤ 0) => have q52 := (fun (q50 : 0 < q5) => have q51 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q50 :);
                                                           (HeckeWeil.Money.absurdLt _ _ q51 q48 :) :); (HeckeWeil.Money.refuteLt _ _ q52 :)
                                                         let q55 := q49⁻¹
                                                         have q59 := fun (q54 : q55 ≤ 0) => have q58 := (fun (q56 : 0 < q49) => have q57 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q49) q56 :);
                                                           (HeckeWeil.Money.absurdLt _ _ q57 q54 :) :); (HeckeWeil.Money.refuteLt _ _ q58 :)
                                                         let q61 := HeckeWeil.Money.scale 1 q49
                                                         let q62 := HeckeWeil.Money.scale 100 q5
                                                         let q64 := Real.log (q4 ^ 100)
                                                         let q65 := Real.log (P u)
                                                         let q68 := Real.log q27
                                                         let q69 := Real.log q5
                                                         let q70 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q69
                                                         let q71 := Real.log q65
                                                         let q72 := q49 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999
                                                         let q73 := Real.log q72
                                                         let q74 := Real.log q21
                                                         let q75 := q49 ^ 2
                                                         let q76 := q75⁻¹
                                                         let q77 := HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0 * q76
                                                         let q78 := Real.log q77
                                                         let q79 := Real.log q76
                                                         let q80 := Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) + q79
                                                         let q81 := HeckeWeil.Money.scale 1000000 q73
                                                         let q82 := Real.log q49
                                                         let q83 := HeckeWeil.Money.scale 1000001 q82
                                                         let q84 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q69
                                                         let q85 := Real.log q75
                                                         let q86 := -q85
                                                         let q87 := HeckeWeil.Money.scale 2 q82
                                                         let q88 := Real.log q55
                                                         let q89 := -q82
                                                         let q90 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q78
                                                         let q92 := HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0 * (Nat.cast N)⁻¹
                                                         let q93 := q77 + q92
                                                         let q94 := HeckeWeil.Money.scale 2 q77
                                                         let q95 := HeckeWeil.Money.scale 2 q92
                                                         let q97 := Real.log (Nat.cast N)⁻¹
                                                         let q98 := Real.log (Nat.cast N)
                                                         let q99 := Real.log (P u ^ 200000)
                                                         let q100 := Real.log q92
                                                         let q101 := Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) + q97
                                                         let q102 := q69 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q136 := HeckeWeil.Money.scale 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 q65
                                                         let q137 := q136 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333337868077939241309688472706424722173089284096000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have q138 := HeckeWeil.Money.payLeaf 0 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 q49
                                                         let q139 := HeckeWeil.Money.scale 11614971457568032886216519933671021617698133333333333333333333333333333333333333333333333333333333229825353692070051464526194292430657085054648320000000000 q5
                                                         have q140 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1) _
                                                           (HeckeWeil.Money.payRight _ _ _ q139 _ q138)
                                                         let q141 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 q69
                                                         let q142 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q82
                                                         let q143 := q141 + q142
                                                         let q144 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q97
                                                         let q145 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q88 + q144)
                                                         let q146 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197248000
                                                           (Real.log 1) + q143 + q145
                                                         have q147 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q137 _ q140)
                                                         let q148 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q98
                                                         let q149 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q100
                                                         let q150 := q149 + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
                                                         let q151 := q148 + q150
                                                         let q152 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q99
                                                         let q153 := HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 q68
                                                         let q154 := HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q153
                                                         let q155 := q152 + q154
                                                         let q156 := HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 q74
                                                         let q157 := q156 + (HeckeWeil.Money.scale 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 q64 + HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q158 := q151 + q155 + q157
                                                         let q159 := HeckeWeil.Money.scale 0 q49
                                                         let q160 := HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1 + (q139 + q159) + q137 + q146 + q158
                                                         let q161 := HeckeWeil.Money.scale 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 q49
                                                         let q162 := HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1 + (q139 + q161)
                                                         let q163 := q162 + q137 + q146
                                                         have q164 := HeckeWeil.Money.payScale 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 1 q160
                                                           (q163 + q158) q49 (HeckeWeil.Money.payLeft _ _ _ q158 _ q147)
                                                         have q165 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1) _
                                                           (@HeckeWeil.Money.payLeft 11614971457568032886216519933671021617698133331626666666666666666666666666666666666666666666666666563158687025403384797859527625763990418387981644095461300 q139 _ q159 q5
                                                           (@HeckeWeil.Money.payLeaf 11614971457568032886216519933671021617698133333333333333333333333333333333333333333333333333333333229825353692070051464526194292430657085054648320000000000 11614971457568032886216519933671021617698133331626666666666666666666666666666666666666666666666666563158687025403384797859527625763990418387981644095461300 q5))
                                                         have q166 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q137 _ q165)
                                                         let q167 := HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1 + (HeckeWeil.Money.scale 23229942915136065772433039867342043235396266664959999999999999999999999999999999999999999999999999792984040717473436262385721918194647503442629964095461300 q5 + q159)
                                                         let q168 := q167 + q137
                                                         have q169 := HeckeWeil.Money.payScale 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 100 q160
                                                           (q168 + q146 + q158) q5 (HeckeWeil.Money.payLeft _ _ _ q158 _ q166)
                                                         have q171 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197248000
                                                           (Real.log 1)) _ (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q142 _ q141 q82
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q82))
                                                         have q172 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q171)
                                                         have q173 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q172)
                                                         let q174 := q141 + HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333322982535369207005146452619429243065708505464832000 q82
                                                         let q175 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197248000
                                                           (Real.log 1) + q174
                                                         have q176 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ _ q144 q88
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q88))
                                                         have q177 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q176)
                                                         have q179 := HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q97
                                                         let q180 := HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333322982535369207005146452619429243065708505464832000 q88
                                                         have q181 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payRight _ _ _ q180 _ q179)
                                                         have q182 := HeckeWeil.Money.payRight _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q181)
                                                         have q183 := HeckeWeil.Money.payLeft _ _ _ q157 _
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ q151 q155 q98
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ q148 q150 q98
                                                           (@HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q98)))
                                                         let q184 := q180 + HeckeWeil.Money.scale 0 q97
                                                         let q185 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q184
                                                         let q186 := q175 + q185
                                                         let q187 := q168 + q186
                                                         have q188 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q187 _ q183)
                                                         have q191 := HeckeWeil.Money.payLeft _ _ _ q186 _
                                                           (@HeckeWeil.Money.payRight 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 _ q137 q167 q65
                                                           (@HeckeWeil.Money.payLeft 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 _ q136 _ q65
                                                           (@HeckeWeil.Money.payLeaf 0 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 q65)))
                                                         let q192 := HeckeWeil.Money.scale 0 q98
                                                         let q193 := q192 + q150
                                                         let q194 := q193 + q155 + q157
                                                         let q195 := HeckeWeil.Money.scale 0 q65
                                                         let q196 := q195 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333337868077939241309688472706424722173089284096000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q197 := q167 + q196 + q186
                                                         have q198 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 200000
                                                           (q197 + q194) (q187 + q194) q65 (HeckeWeil.Money.payLeft _ _ _ q194 _ q191)
                                                         have q199 := HeckeWeil.Money.payLeft _ _ _ q157 _
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q155 _ q193 q99
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q152 _ q154 q99
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q99)))
                                                         have q201 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1) _
                                                           (@HeckeWeil.Money.payLeft 11614971457568032886216519933671021617698133333333333333333333333333333333333333333333333333333333229825353692070051464526194292430657085054648320000000000 _ _ q159 q5
                                                           (@HeckeWeil.Money.payLeaf 11614971457568032886216519933671021617698133331626666666666666666666666666666666666666666666666666563158687025403384797859527625763990418387981644095461300 11614971457568032886216519933671021617698133333333333333333333333333333333333333333333333333333333229825353692070051464526194292430657085054648320000000000 q5))
                                                         have q202 := HeckeWeil.Money.payLeft _ _ _ q186 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q201)
                                                         let q203 := HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333322982535369207005146452619429243065708505464832000 q99
                                                         let q204 := q203 + q154
                                                         let q205 := q193 + q204
                                                         let q206 := q205 + q157
                                                         let q207 := HeckeWeil.Money.scale 11614971457568032886216519933671021617698133331626666666666666666666666666666666666666666666666666563158687025403384797859527625763990418387981644095461300 q5
                                                         let q208 := q207 + q159
                                                         let q209 := HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1 + q208 + q196 + q186
                                                         have q210 := HeckeWeil.Money.payScale 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 100
                                                           (q209 + q206) (q197 + q206) q5 (HeckeWeil.Money.payLeft _ _ _ q206 _ q202)
                                                         have q211 := HeckeWeil.Money.payLeaf 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 q64
                                                         have q212 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q211
                                                         have q213 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q156 _ q212)
                                                         have q214 := HeckeWeil.Money.payRight _ _ _ q209 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q213)
                                                         have q216 := HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 83188839428785733028229703789958775312390029312000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                         have q217 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q208 _ q216)
                                                         let q218 := HeckeWeil.Money.scale 232299429151360657724330398673420432353962666666666666666666666666666666666666666666666666666666664596507073841401029290523885848613141701092966400000000 q64
                                                         let q219 := q205 + (q156 + (q218 + HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q220 := HeckeWeil.Money.payLeft _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q217)
                                                         let q221 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1 + q208
                                                         let q222 := q221 + q196
                                                         let q223 := q222 + q186
                                                         let q224 := q223 + q219
                                                         have q225 := HeckeWeil.Money.payScale 8318883942878573302822970378995877531239002931200 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q224
                                                           (q209 + q219) 1 q220
                                                         have q226 := HeckeWeil.Money.payLeaf 8318883942878573302822970378995877531239002931200 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         have q227 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333337868077939241309688472706424722173089284096000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q226
                                                         have q228 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q227)
                                                         have q229 := HeckeWeil.Money.payLeft _ _ _ q219 _ (HeckeWeil.Money.payLeft _ _ _ q186 _ q228)
                                                         have q230 := HeckeWeil.Money.payScale 8318883942878573302822970378995877531239002931200 1 q224
                                                           (q221 + (q195 + (HeckeWeil.Money.scale 16637767885757146605645940757991755062478005862400
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333337868077939241309688472706424722173089284096000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q186 + q219)
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q229
                                                         have q233 := HeckeWeil.Money.payLeaf 8318883942878573302822970378995877531239002931200 8318883942878573302822970378995877531239002931200 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         have q234 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payRight _ _ _ q218 _ q233)
                                                         have q235 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q234
                                                         have q236 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q235)
                                                         have q238 := HeckeWeil.Money.payRight _ _ _ q222 _
                                                           (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999976154919110931934416855958764868721031519194316800 _ q175 q185 _
                                                           (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999976154919110931934416855958764868721031519194316800 _ _ q174 _
                                                           (@HeckeWeil.Money.payLeaf 8318883942878573302822970378995877531239002931200 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999976154919110931934416855958764868721031519194316800 _)))
                                                         let q239 := q218 + HeckeWeil.Money.scale 16637767885757146605645940757991755062478005862400 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         let q240 := q156 + q239
                                                         let q241 := q240 + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         have q242 := HeckeWeil.Money.payLeft _ _ _ (q205 + q241) _ q238
                                                         have q244 := HeckeWeil.Money.payLeft _ _ _ q204 _
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ q150 q192 _
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ _ q149 _
                                                           (@HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _)))
                                                         let q245 := HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 (Real.log 1) + q174 + q185
                                                         let q246 := q222 + q245
                                                         have q247 := HeckeWeil.Money.payRight _ _ _ q246 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q244)
                                                         have q248 := HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         have q249 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q248
                                                         have q250 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q249
                                                         let q251 := q192 + (q149 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) + q204
                                                         have q252 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q250)
                                                         let q253 := q251 + q241
                                                         let q254 := q251 + (q240 + (HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333322982535369207005146452619429243065708505464832000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q255 := q246 + q254
                                                         have q256 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 1
                                                           (q246 + q253) q255 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) (HeckeWeil.Money.payRight _ _ _ q246 _ q252)
                                                         have q257 := HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
                                                         have q258 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333322982535369207005146452619429243065708505464832000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q257
                                                         have q259 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q258
                                                         have q260 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q259)
                                                         have q261 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q256 (HeckeWeil.Money.payRight _ _ _ q246 _ q260)
                                                         have q264 := HeckeWeil.Money.payLeaf 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333337868077939241309688472706424722173089284096000000 15099462894838442752081475913772328103007573333333333333333333333333333333333333333333333333333333198772959799691066903884052580159854210571042816000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q264
                                                         have q266 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q265)
                                                         have q267 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q245 _ q266)
                                                         let q268 := q221 + (q195 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 135944223428110420063882586396522366177553066666666666666666666666666666666666666666666666666666666536641037738932376592356759004882027299855138816000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                         have q269 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 26 q255
                                                           (q268 + q245 + q254) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q267
                                                         have q270 := HeckeWeil.Money.payLeaf 8318883942878573302822970378995877531239002931200 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log 1)
                                                         have q271 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q270)
                                                         have q272 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q271)
                                                         have q274 := HeckeWeil.Money.payLeaf 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000 5807485728784016443108259966835510808849066666666666666666666666666666666666666666666666666666666614912676846035025732263097146215328542527324160000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q275 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q274
                                                         have q276 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q275
                                                         have q277 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q276)
                                                         let q278 := q268 + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200
                                                           (Real.log 1) + q174 + q185)
                                                         let q279 := q251 + (q240 + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 12195720030446434530527345930354572698583039999999999999999999999999999999999999999999999999999999891316621376673554037752504007052189939307380736000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q280 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 10
                                                           (q278 + q253) (q278 + q279) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q278 _ q277)
                                                         have q281 := HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log 1)
                                                         have q282 := HeckeWeil.Money.payLeft _ _ _ q185 _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q281)
                                                         have q283 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q282)
                                                         have q285 := HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q286 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333331301419312085578449275589808238943239744467763200
                                                           (Real.log 1) + q174) _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q285)
                                                         have q287 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payRight _ _ _ q268 _ q286)
                                                         have q288 := HeckeWeil.Money.payLeaf 12195720030446434530527345930354572698583039999999999999999999999999999999999999999999999999999999891316621376673554037752504007052189939307380736000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q289 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q288
                                                         have q290 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q289
                                                         have q291 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q290)
                                                         let q292 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q184
                                                         let q293 := HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333331301419312085578449275589808238943239744467763200
                                                           (Real.log 1) + q174 + q292
                                                         let q294 := q268 + q293
                                                         let q295 := q240 + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 12776468603324836174838171927038123779467946666666666666666666666666666666666666666666666666666666552807889061277056610978813721673722793560113152000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q296 := q251 + q295
                                                         let q297 := q294 + q296
                                                         have q298 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 1
                                                           (q294 + q279) q297 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q294 _ q291)
                                                         have q299 := HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q300 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 12776468603324836174838171927038123779467946666666666666666666666666666666666666666666666666666666552807889061277056610978813721673722793560113152000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q299
                                                         have q301 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q300
                                                         have q302 := HeckeWeil.Money.payRight _ _ _ q251 _ (HeckeWeil.Money.payRight _ _ _ q240 _ q301)
                                                         have q303 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q298 (HeckeWeil.Money.payRight _ _ _ q294 _ q302)
                                                         have q305 := HeckeWeil.Money.payLeaf 135944223428110420063882586396522366177553066666666666666666666666666666666666666666666666666666666536641037738932376592356759004882027299855138816000 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333322982535369207005146452619429243065708505464832000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q305
                                                         have q307 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q306)
                                                         have q308 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q293 _ q307)
                                                         let q309 := q221 + (q195 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 137105720573867223352504238389889468339322879999999999999999999999999999999999999999999999999999999859623573108139381738809378434125093008360603648000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                         have q310 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 2 q297
                                                           (q309 + q293 + q296) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q308
                                                         have q311 := HeckeWeil.Money.payLeaf 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333331301419312085578449275589808238943239744467763200 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log 1)
                                                         have q312 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q174 _ q311)
                                                         have q313 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payRight _ _ _ q309 _ q312)
                                                         have q317 := HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q100
                                                         have q318 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ q317
                                                         have q319 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q318)
                                                         let q320 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1) + q174
                                                         let q321 := q309 + (q320 + q292)
                                                         have q322 := HeckeWeil.Money.payRight _ _ _ q321 _ (HeckeWeil.Money.payLeft _ _ _ q295 _ q319)
                                                         have q323 := HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
                                                         let q324 := HeckeWeil.Money.scale 0 q100
                                                         have q325 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q324 _ q323)
                                                         have q326 := HeckeWeil.Money.payLeft _ _ _ q295 _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q325)
                                                         let q327 := q324 + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))
                                                         let q328 := q192 + q327
                                                         let q329 := q328 + q204
                                                         let q330 := q329 + q295
                                                         have q331 := HeckeWeil.Money.payLeft _ _ _ q330 _
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ _ q309 q97
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q292 _ q320 q97
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q184 _ _ q97
                                                           (HeckeWeil.Money.payRight _ _ _ q180 _ q179))))
                                                         have q332 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q321 _ q326) q331
                                                         let q334 := q180 + q144
                                                         have q335 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1)) _ (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q142 _ q141 q82
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q82))
                                                         have q336 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q334) _ q335
                                                         have q337 := HeckeWeil.Money.payLeft _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q309 _ q336)
                                                         let q338 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1) + q143
                                                         have q339 := HeckeWeil.Money.payRight _ _ _ q338 _
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ _ q334 _ q285)
                                                         have q340 := HeckeWeil.Money.payLeft _ _ _ q330 _ (HeckeWeil.Money.payRight _ _ _ q309 _ q339)
                                                         let q341 := HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q334
                                                         have q342 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1)) _ (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q141 _ q142 q69
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q69))
                                                         have q343 := HeckeWeil.Money.payRight _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q342)
                                                         have q344 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q340 (HeckeWeil.Money.payLeft _ _ _ q330 _ q343)
                                                         have q349 := fun (q345 : 0 < q55) => have q348 := (fun (q346 : q49 ≤ 0) => have q347 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q49) q346 :);
                                                           (HeckeWeil.Money.absurdLe _ _ q347 q345 :) :); (HeckeWeil.Money.refuteLe _ _ q348 :)
                                                         have q352 := HeckeWeil.Money.payRight _ _ _ q328 _ (@HeckeWeil.Money.payRight 8318883942878573302822970378995877531239002931200 _ q154 q203 _
                                                           (@HeckeWeil.Money.payLeft 8318883942878573302822970378995877531239002931200 _ _ q153 _ (@HeckeWeil.Money.payLeaf 0 8318883942878573302822970378995877531239002931200 _)))
                                                         let q353 := HeckeWeil.Money.scale 0 q74 + q239
                                                         let q354 := q353 + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 12776468603324836174838171927038123779467946666666666666666666666666666666666666666666666666666666552807889061277056610978813721673722793560113152000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q355 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1) + (HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333331301419312085578449275589808238943239744467763200 q69 + q142) + q341
                                                         let q356 := q309 + q355
                                                         have q357 := HeckeWeil.Money.payRight _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q352)
                                                         have q358 := HeckeWeil.Money.payLeaf 0 8318883942878573302822970378995877531239002931200 q74
                                                         have q359 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 12776468603324836174838171927038123779467946666666666666666666666666666666666666666666666666666666552807889061277056610978813721673722793560113152000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q239 _ q358)
                                                         have q360 := HeckeWeil.Money.payRight _ _ _ q356 _ (HeckeWeil.Money.payRight _ _ _ q329 _ q359)
                                                         have q361 := HeckeWeil.Money.payLeaf 8318883942878573302822970378995877531239002931200 8318883942878573302822970378995877531239002931200 q68
                                                         have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q361
                                                         have q363 := HeckeWeil.Money.payRight _ _ _ q328 _ (HeckeWeil.Money.payRight _ _ _ q203 _ q362)
                                                         have q364 := HeckeWeil.Money.payRight _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q363)
                                                         have q369 := HeckeWeil.Money.payLeaf 16260960040595246040703127907139430264777386666666666666666666666666666666666666666666666666666666521755495168898072050336672009402919919076507648000 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333337868077939241309688472706424722173089284096000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q369
                                                         have q371 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q370)
                                                         let q372 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 16637767885757146605645940757991755062478005862400 q68
                                                         let q373 := q328 + (q203 + q372)
                                                         let q374 := q373 + q354
                                                         have q375 := HeckeWeil.Money.payLeft _ _ _ q374 _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q371)
                                                         let q376 := q195 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 16260960040595246040703127907139430264777386666666666666666666666666666666666666666666666666666666521755495168898072050336672009402919919076507648000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q377 := q221 + q376 + q355 + q374
                                                         have q378 := HeckeWeil.Money.payScale 12084476053327197731180111048275003807454549333333333333333333333333333333333333333333333333333333333786807793924130968847270642472217308928409600 10000 q377
                                                           (q356 + q374) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q375
                                                         have q379 := HeckeWeil.Money.payLeft _ _ _ q355 _
                                                           (@HeckeWeil.Money.payLeft 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 q221 _ q376 _
                                                           (@HeckeWeil.Money.payLeft 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 _ _ q208 _
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 _)))
                                                         let q380 := HeckeWeil.Money.scale 84350336574542536316851355783325877474159842645333333333333333333333333333333333333333333333333333339620303254964151752098560187234820770983470694400 1 + q208
                                                         let q381 := q380 + q376 + q355
                                                         let q382 := q381 + q374
                                                         have q383 := HeckeWeil.Money.payScale 12084476053327197731180111048275003807454549333333333333333333333333333333333333333333333333333333333786807793924130968847270642472217308928409600 6932 q377 q382 1
                                                           (HeckeWeil.Money.payLeft _ _ _ q374 _ q379)
                                                         have q384 := HeckeWeil.Money.payLeaf 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q385 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q384
                                                         have q386 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q385
                                                         have q387 := HeckeWeil.Money.payRight _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q353 _ q386)
                                                         let q388 := q373 + (q353 + (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q389 := q381 + q388
                                                         have q390 := HeckeWeil.Money.payScale 1559627515054301290873800284062270969173333333333333333333333333333333333333333333333333333333333319434556770175421949582374721883999364448256000 4096 q389 q382
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q381 _ q387)
                                                         have q391 := HeckeWeil.Money.payLeaf 16260960040595246040703127907139430264777386666666666666666666666666666666666666666666666666666666521755495168898072050336672009402919919076507648000 29667234591362919155001429003432518375615146666666666666666666666666666666666666666666666666666666402284138882276876324955931959677435910534725632000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q391
                                                         have q393 := HeckeWeil.Money.payRight _ _ _ q380 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q392)
                                                         have q394 := HeckeWeil.Money.payLeft _ _ _ q388 _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q393)
                                                         let q395 := q380 + (q195 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 45928194631958165195704556910571948640392533333333333333333333333333333333333333333333333333333332924039634051174948375292603969080355829611233280000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q355
                                                         have q396 := HeckeWeil.Money.payScale 1559627515054301290873800284062270969173333333333333333333333333333333333333333333333333333333333319434556770175421949582374721883999364448256000 19022 q389
                                                           (q395 + q388) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q394
                                                         have q397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q74) _ (HeckeWeil.Money.payRight _ _ _ q218 _ q233)
                                                         have q398 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q397
                                                         have q399 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q373 _ q398)
                                                         have q400 := HeckeWeil.Money.payLeft _ _ _ (q218 + HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q358
                                                         have q401 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 6388234301662418087419085963519061889733973333333333333333333333333333333333333333333333333333333276403944530638528305489406860836861396780056576000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q400
                                                         have q402 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q373 _ q401)
                                                         have q405 := HeckeWeil.Money.payLeaf 0 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 q65
                                                         have q406 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 45928194631958165195704556910571948640392533333333333333333333333333333333333333333333333333333332924039634051174948375292603969080355829611233280000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q405
                                                         have q407 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payRight _ _ _ q380 _ q406)
                                                         have q408 := HeckeWeil.Money.payLeft _ _ _ (q373 + q157) _ q407
                                                         have q410 := HeckeWeil.Money.payLeft _ _ _ q157 _
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ _ q328 q99
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q152 q203 q372 q99
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q99)))
                                                         let q411 := q136 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 45928194631958165195704556910571948640392533333333333333333333333333333333333333333333333333333332924039634051174948375292603969080355829611233280000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q412 := q380 + q411 + q355
                                                         have q413 := HeckeWeil.Money.payLeaf 0 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q98
                                                         have q414 := HeckeWeil.Money.payLeft _ _ _ (q152 + q372) _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q413)
                                                         have q415 := HeckeWeil.Money.payRight _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q414)
                                                         have q417 := HeckeWeil.Money.payLeft _ _ _ q355 _
                                                           (@HeckeWeil.Money.payLeft 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 q380 _ q411 q49
                                                           (@HeckeWeil.Money.payRight 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 q208 _ _ q49
                                                           (@HeckeWeil.Money.payRight 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 q159 q161 q207 q49 q138)))
                                                         let q418 := q148 + q327
                                                         have q419 := HeckeWeil.Money.payLeft _ _ _ (q418 + (q152 + q372) + q157) _ q417
                                                         let q422 := q207 + q161
                                                         let q423 := HeckeWeil.Money.scale 84350336574542536316851355783325877474159842645333333333333333333333333333333333333333333333333333339620303254964151752098560187234820770983470694400 1 + q422
                                                         let q424 := q423 + q411
                                                         have q425 := HeckeWeil.Money.payRight _ _ _ (q424 + q355) _ (@HeckeWeil.Money.payLeft 8318883942878573302822970378995877531239002931200 _ _ q157 q68
                                                           (@HeckeWeil.Money.payRight 8318883942878573302822970378995877531239002931200 _ _ q418 q68
                                                           (@HeckeWeil.Money.payRight 8318883942878573302822970378995877531239002931200 _ q372 q152 q68 q362)))
                                                         have q426 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1)) _ (@HeckeWeil.Money.payLeft 8318883942878573302822970378995877531239002931200 _ _ q142 q69
                                                           (@HeckeWeil.Money.payLeaf 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333331301419312085578449275589808238943239744467763200 8318883942878573302822970378995877531239002931200 q69))
                                                         have q427 := HeckeWeil.Money.payRight _ _ _ q424 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q426)
                                                         let q428 := q152 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q153)
                                                         let q429 := q418 + q428 + q157
                                                         have q431 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1)) _ (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 q141 _ q142 q69
                                                           (@HeckeWeil.Money.payLeaf 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 q69))
                                                         let q432 := q136 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 120264011960393575667490284486066486993660586666666666666666666666666666666666666666666666666666666659739042368880660509600455952108885172553357721600
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q433 := HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1 + q422 + q432
                                                         have q434 := HeckeWeil.Money.payRight _ _ _ q433 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q431)
                                                         let q435 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999992792686996689081022501899522860476093997200179200
                                                           (Real.log 1) + (HeckeWeil.Money.scale 1161497145756803288621651993367102161769813333333333333333333333333333333333333333333333333333333339620303254964151752098560187234820770983470694400 q69 + q142) + q341
                                                         have q436 := HeckeWeil.Money.payLeft _ _ _ q435 _
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 _ q423 q432 _
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 _ _ q422 _
                                                           (@HeckeWeil.Money.payLeaf 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 _)))
                                                         have q437 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q429 _ q434) (HeckeWeil.Money.payLeft _ _ _ q429 _ q436)
                                                         have q438 := HeckeWeil.Money.payLeaf 45928194631958165195704556910571948640392533333333333333333333333333333333333333333333333333333332924039634051174948375292603969080355829611233280000 74335817328435410471785727575494538353268053333333333333333333333333333333333333333333333333333333735699408317705712134307851983028529342942124441600
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q439 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q438
                                                         have q440 := HeckeWeil.Money.payRight _ _ _ q423 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q439)
                                                         have q441 := HeckeWeil.Money.payLeft _ _ _ q429 _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q440)
                                                         let q442 := q424 + q435 + q429
                                                         have q443 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 128 q442
                                                           (q423 + q432 + q435 + q429) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q441
                                                         have q444 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q437 (HeckeWeil.Money.payNeg _ _ _ _ q443)
                                                         let q445 := q338 + q341
                                                         have q446 := HeckeWeil.Money.payScale 1706666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666675904538700 340282366920938463463374607431768211456
                                                           (q433 + q445 + q429) q442 q102 q444
                                                         have q447 := HeckeWeil.Money.payLeaf 11614971457568032886216519933671021617698133331626666666666666666666666666666666666666666666666666563158687025403384797859527625763990418387981644095461300 1706666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666675904538700 q5
                                                         have q448 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 83769588001664134672540529786642326393274935978666666666666666666666666666666666666666666666666666669810151627482075876049280093617410385491735347200 1) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q161 _ q447)
                                                         have q449 := HeckeWeil.Money.payLeft _ _ _ q445 _ (HeckeWeil.Money.payLeft _ _ _ q432 _ q448)
                                                         have q454 := fun (q450 : 0 < q49) => have q453 := (fun (q451 : q5 ≤ 0) => have q452 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q451 :);
                                                           (HeckeWeil.Money.absurdLe _ _ q452 q450 :) :); (HeckeWeil.Money.refuteLe _ _ q453 :)
                                                         have q458 := HeckeWeil.Money.payLeaf 120264011960393575667490284486066486993660586666666666666666666666666666666666666666666666666666666659739042368880660509600455952108885172553357721600 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q459 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q458
                                                         have q460 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q459)
                                                         let q461 := q338 + q145
                                                         have q462 := HeckeWeil.Money.payLeft _ _ _ q429 _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q460)
                                                         let q463 := q162 + q432
                                                         let q464 := q162 + (q136 + (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333321230310053484163082826765666730418026806090137600
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                         let q465 := q464 + q461
                                                         have q466 := HeckeWeil.Money.payScale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 1
                                                           (q463 + q461 + q429) (q465 + q429) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q462
                                                         have q467 := HeckeWeil.Money.payLeft _ _ _
                                                           (HeckeWeil.Money.scale 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ q317
                                                         have q468 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q467)
                                                         have q469 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q468)
                                                         have q475 := fun (q470 : q90 ≤ q88) (q471 : 0 < q55) => have q474 := (fun (q472 : q55 < q94) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q55 q88
                                                           (HeckeWeil.Money.Bridge.right q55) _ q94 q90 (@HeckeWeil.Money.Bridge.dyadic _ q77 q78 (@HeckeWeil.Money.Bridge.right q77) 1) q471 q472) q470 :);
                                                           (HeckeWeil.Money.refuteLt _ _ q474 :)
                                                         have q480 := HeckeWeil.Money.DB.scaleSame 134399999999999999999999 0 q76
                                                         have q489 := HeckeWeil.Money.payRight _ _ _ q464 _ (@HeckeWeil.Money.payLeft 8318883942878573302822970378995877531239002931200 _ q338 q145 _
                                                           (@HeckeWeil.Money.payLeft 8318883942878573302822970378995877531239002931200 _ _ q143 _
                                                           (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197248000 8318883942878573302822970378995877531239002931200 _)))
                                                         let q490 := q151 + q428 + q157
                                                         have q491 := HeckeWeil.Money.payLeaf 120844760533271977311801110482750038074545493333333333333333333333333333333333333333333333333333333321230310053484163082826765666730418026806090137600 16637767885757146605645940757991755062478005862400
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8318883942878573302822970378995877531239002931200
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q491
                                                         have q493 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q492)
                                                         have q494 := HeckeWeil.Money.payLeft _ _ _ q490 _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q493)
                                                         have q495 := HeckeWeil.Money.payScale 8318883942878573302822970378995877531239002931200 2 (q464 + q146 + q490) (q163 + q490) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q494
                                                         have q496 := HeckeWeil.Money.payRight _ _ _ q151 _ (@HeckeWeil.Money.payRight 8318883942878573302822970378995877531239002931200 _ q154 q152 _
                                                           (@HeckeWeil.Money.payLeft 8318883942878573302822970378995877531239002931200 _ _ q153 _ (@HeckeWeil.Money.payLeaf 0 8318883942878573302822970378995877531239002931200 _)))
                                                         have q497 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q496)
                                                         have q498 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q506 := fun (q60 : q61 = q62 → q26 = q27 → 0 < q49 → q5 ≤ q26 → 0 < q27) (q63 : q61 = q62 → q64 = q62 → q64 ≤ q65 → 0 < q49 → HeckeWeil.Money.scale 32 q5 ≤ q65)
                                                           (q66 : q61 = q62 → q64 = q62 → q64 ≤ q65 → 0 < q49 → HeckeWeil.Money.scale 64 q5 < q65) (q67 : (q68 ≤ q69) → (q70 < q71) → (q71 ≤ q73) → (q68 = Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q74) → (q78 = q80) → (q81 = q83) → (q82 = q84) → (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q74) → (HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) → (HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) → (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) → (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) → (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) → (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) → (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) → (HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) → (HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) → (Real.log 1 = 0) → (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) → (HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) → (q79 = q86) → (q85 = q87) → (q88 = q89) → (@LT.lt ℝ _ 0 1) → q90 ≤ q88)
                                                           (q91 : q93 = q93 → q55 < q93 → q94 ≤ q55 → q55 < q95) (q96 : q61 = q62 → q88 = q89 → q97 = -q98 → q99 = HeckeWeil.Money.scale 200000 q65 → q64 = q62 → Real.log 1 = 0 → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0) → Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q100 = q101 → q82 = q84 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → q64 ≤ q65 → q99 ≤ q98 → 0 < q49 → HeckeWeil.Money.scale 340282366920938463463374607431768211456 q102 ≤ q5 → q88 < HeckeWeil.Money.scale 1
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q100 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q103 : q27 ≤ q5) (q104 : q100 = q101)
                                                           (q105 : q99 ≤ q98) (q106 : q64 ≤ q65) (q107 : q5 ≤ q26) (q108 : q26 = q27) (q109 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q74) (q110 : HeckeWeil.Money.scale 4096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q111 : HeckeWeil.Money.scale 4096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q112 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q113 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q114 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q115 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (q116 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) (q117 : Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q118 : Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0)) (q119 : HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q120 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           (q121 : Real.log 1 = 0) (q122 : q65 ≤ q72) (q123 : q55 < q93) (q124 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           (q125 : HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                           (q126 : q64 = q62) (q127 : q99 = HeckeWeil.Money.scale 200000 q65) (q128 : q93 = q93) (q129 : q97 = -q98) (q130 : q79 = q86) (q131 : q85 = q87) (q132 : q88 = q89) (q133 : q61 = q62)
                                                           (q134 : @LT.lt ℝ _ 0 1) => have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q164 q169 (HeckeWeil.Money.weakenEq _ _ q133) :); have q178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q173
                                                           (HeckeWeil.Money.payLeft _ _ _ q158 _ q177) (HeckeWeil.Money.flipEq _ _ q132) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q182) q188
                                                           (HeckeWeil.Money.weakenEq _ _ q129) :); have q190 := (HeckeWeil.Money.stepLL _ _ _ q170 (HeckeWeil.Money.stepLL _ _ _ q178 q189) :);
                                                           have q200 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 (HeckeWeil.Money.payRight _ _ _ q197 _ q199) (HeckeWeil.Money.flipEq _ _ q127) :);
                                                           have q215 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q210 q214 (HeckeWeil.Money.flipEq _ _ q126) :); have q231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q225 q230
                                                           (@HeckeWeil.Money.flipEq _ _ q125) :); have q232 := (HeckeWeil.Money.stepLL _ _ _ q200 (HeckeWeil.Money.stepLL _ _ _ q215 q231) :);
                                                           have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q229 q236 (@HeckeWeil.Money.flipEq _ _ q124) :); have q243 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q242
                                                           (@HeckeWeil.Money.payZero 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999976154919110931934416855958764868721031519194316800 _)
                                                           (HeckeWeil.Money.weakenEq _ _ q121) :); have q262 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q247 q261 (@HeckeWeil.Money.weakenEq _ _ q118) :);
                                                           have q263 := (HeckeWeil.Money.stepLL _ _ _ q237 (HeckeWeil.Money.stepLL _ _ _ q243 q262) :); have q273 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q246 _ q260) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 q272) (@HeckeWeil.Money.weakenEq _ _ q117) :); have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q253 q254 _ _ q252)
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q280 q283) (@HeckeWeil.Money.weakenEq _ _ q114) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q287 q303
                                                           (@HeckeWeil.Money.weakenEq _ _ q113) :); have q314 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q294 _ q302) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q310 q313)
                                                           (@HeckeWeil.Money.weakenEq _ _ q112) :); have q315 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q273 q284) (HeckeWeil.Money.stepLL _ _ _ q304 q314) :);
                                                           have q316 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q190 q232) (HeckeWeil.Money.stepLL _ _ _ q263 q315) :);
                                                           have q333 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q332 (HeckeWeil.Money.weakenEq _ _ q104) :); have q403 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q390 q396 q111) (HeckeWeil.Money.payLe _ _ _ _ _ _ q399 q402 q109) :); have q404 := (HeckeWeil.Money.stepTL _ _ _
                                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q378 q383 q119) q403 :); have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 _ _ q395 q64
                                                           (@HeckeWeil.Money.payRight 116149714575680328862165199336710216176981333333333333333333333333333333333333333333333333333333332298253536920700514645261942924306570850546483200000000 q157 _ q373 q64 q213)) q408 q106 :);
                                                           have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q412 _ q410) q415 q105 :); have q505 := (fun (q135 : 0 < q55) =>
                                                           have q350 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q349 q135) :); have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q344
                                                           (HeckeWeil.Money.weakenEq _ _ q350) :); have q365 := (q60 q133 q108 (HeckeWeil.Money.protectCut _ q349 q135) q107 :); have q366 := (HeckeWeil.Money.flipEq _ _
                                                           (HeckeWeil.Money.DB.mulLogP _ _ q365) :); have q367 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q357 q360) q364 q366 :);
                                                           have q368 := (HeckeWeil.Money.stepLL _ _ _ q333 (HeckeWeil.Money.stepLL _ _ _ q351 q367) :); have q420 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payZero 116149714575680328862165199336710216176981333316266666666666666666666666666666666666666666666666665631586870254033847978595276257639904183879816440954613 _) q419
                                                           (HeckeWeil.Money.protectCut _ q349 q135) :); have q421 := (HeckeWeil.Money.stepLT _ _ _ q409 (HeckeWeil.Money.stepLT _ _ _ q416 q420) :);
                                                           have q430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q425 (HeckeWeil.Money.payLeft _ _ _ q429 _ q427) (@HeckeWeil.Money.Bridge.cmpLe _ q27 q68
                                                           (@HeckeWeil.Money.Bridge.right q27) _ q5 q69 (HeckeWeil.Money.Bridge.right q5) q365 q103) :); have q455 := (HeckeWeil.Money.protectCut _ q454
                                                           (HeckeWeil.Money.protectCut _ q349 q135) :); have q456 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q5) 128 q455 :);
                                                           have q457 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q446 (HeckeWeil.Money.payLeft _ _ _ q429 _ q449) q456 :); have q476 := (q66 q133 q126 q106
                                                           (HeckeWeil.Money.protectCut _ q349 q135) :); have q477 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q69
                                                           (HeckeWeil.Money.Bridge.right q5) 6) _ _ _ (HeckeWeil.Money.Bridge.right q65) q455 q476 :); have q478 := (q63 q133 q126 q106 (HeckeWeil.Money.protectCut _ q349 q135) :);
                                                           have q479 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q69 (HeckeWeil.Money.Bridge.right q5) 5) _ _ _
                                                           (HeckeWeil.Money.Bridge.right q65) q455 q478 :); have q481 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.protectCut _ q349 q135) :); have q482 := (HeckeWeil.Money.DB.Same.pos
                                                           (HeckeWeil.Money.DB.invSame q75) q481 :); have q483 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q480 q482) :); have q484 := (HeckeWeil.Money.relax _ _
                                                           (HeckeWeil.Money.protectCut _ q349 q135) :); have q485 := (q67 (@HeckeWeil.Money.Bridge.cmpLe _ q27 q68 (@HeckeWeil.Money.Bridge.right q27) _ q5 q69
                                                           (HeckeWeil.Money.Bridge.right q5) q365 q103) q477 (HeckeWeil.Money.DB.logPosLe _ _ q479 q122) (HeckeWeil.Money.DB.mulLogP _ _ q365) q483
                                                           (HeckeWeil.Money.DB.rpQ _ 1000000 999999 q484) q350 q109 q110 q111 q112 q113 q114 q115 q116 q119 q120 q121 q124 q125 q130 q131 q132 q134 :); have q486 := (q91 q128 q123
                                                           (HeckeWeil.Money.protectCut _ q475 q485 q135) :); have q487 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q55) _ q95 _
                                                           (@HeckeWeil.Money.Bridge.dyadic _ q92 q100 (@HeckeWeil.Money.Bridge.right q92) 1) q135 q486 :); have q488 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payLeft 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ _ q429 q88
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 _ q445 _ q88
                                                           (@HeckeWeil.Money.payRight 580748572878401644310825996683551080884906666666666666666666666666666666666666666666666666666666661491267684603502573226309714621532854252732416000 q145 q341 q338 q88 q176)))
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q466 q469) q487 :); have q499 := (q96 q133 q132 q129 q127 q126 q121 q118 q117 q114 q113 q112 q104 q350 q120 q111 q106 q105
                                                           (HeckeWeil.Money.protectCut _ q349 q135) q456 q487 :); have q500 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q498 2) q134 q499 :); have q501 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q490 _ q489) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q495 q497) q500 :); have q502 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q430 q457) (HeckeWeil.Money.stepTL _ _ _ q488 q501) :); have q503 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q368 q404)
                                                           (HeckeWeil.Money.stepTT _ _ _ q421 q502) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q316 q503) :) :); (HeckeWeil.Money.refuteLt _ _ q505 :)
                                                         let q512 := HeckeWeil.Money.scale 100 q27 + HeckeWeil.Money.scale 100 q26
                                                         let q513 := q62 + q159 + q512
                                                         have q514 := HeckeWeil.Money.payScale 1 1 q513 (q62 + q61 + q512) q49 (@HeckeWeil.Money.payLeft 1 _ _ _ q49 (@HeckeWeil.Money.payRight 1 q159 q61 q62 q49
                                                           (@HeckeWeil.Money.payLeaf 0 1 q49)))
                                                         have q515 := HeckeWeil.Money.payScale 1 100 q513 (HeckeWeil.Money.scale 200 q5 + q159 + q512) q5 (@HeckeWeil.Money.payLeft 100 _ _ q512 q5 (@HeckeWeil.Money.payLeft 100 q62 _ q159 q5
                                                           (@HeckeWeil.Money.payLeaf 100 100 q5)))
                                                         have q517 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q27) _ (HeckeWeil.Money.payLeaf 0 100 q26)
                                                         have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5 + q159) _ q517
                                                         have q519 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q26) _ (HeckeWeil.Money.payLeaf 100 100 q27)
                                                         have q520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5 + q159) _ q519
                                                         have q522 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q5 + q159 + (HeckeWeil.Money.scale 200 q27 + HeckeWeil.Money.scale 0 q26))
                                                         have q523 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q5) _ (HeckeWeil.Money.payLeaf 0 1 q49)
                                                         have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q27 + HeckeWeil.Money.scale 0 q26) _ q523
                                                         have q530 := fun (q507 : q61 = q62) (q508 : q26 = q27) (q509 : 0 < q49) (q510 : q5 ≤ q26) => have q516 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q514 q515
                                                           (HeckeWeil.Money.weakenEq _ _ q507) :); have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q518 q520 (HeckeWeil.Money.weakenEq _ _ q508) :);
                                                           have q525 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q62 _ q61 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
                                                           (@HeckeWeil.Money.payRight 100 _ q512 _ q26 q517) q510 :); have q529 := (fun (q511 : q27 ≤ 0) => have q526 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q27 _
                                                           (@HeckeWeil.Money.payRight 100 _ _ _ q27 q519) (@HeckeWeil.Money.payZero 100 _) q511) q525 :); have q527 := (HeckeWeil.Money.stepTL _ _ _
                                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q522 q524 q509) q526 :); have q528 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q516 q521) q527 :);
                                                           (HeckeWeil.Money.crash _ q528 :) :); (HeckeWeil.Money.refuteLe _ _ q529 :)
                                                         let q536 := HeckeWeil.Money.scale 2500 q5
                                                         let q537 := HeckeWeil.Money.scale 25 q65 + HeckeWeil.Money.scale 25 q64
                                                         let q538 := q536 + q159 + q537
                                                         let q539 := HeckeWeil.Money.scale 17 q49
                                                         let q540 := q536 + q539 + q537
                                                         have q541 := HeckeWeil.Money.payScale 17 1 q538 q540 q49 (@HeckeWeil.Money.payLeft 17 _ _ _ q49 (@HeckeWeil.Money.payRight 17 q159 _ _ q49 (@HeckeWeil.Money.payLeaf 0 17 q49)))
                                                         let q542 := HeckeWeil.Money.scale 4200 q5 + q159 + q537
                                                         have q543 := HeckeWeil.Money.payScale 17 100 q538 q542 q5 (@HeckeWeil.Money.payLeft 1700 _ _ q537 q5 (@HeckeWeil.Money.payLeft 1700 q536 _ q159 q5
                                                           (@HeckeWeil.Money.payLeaf 2500 1700 q5)))
                                                         have q545 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 1700 q5 + q159 + q537) q542 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q537 q5
                                                           (@HeckeWeil.Money.payLeft 2500 _ _ q159 q5 (@HeckeWeil.Money.payLeaf 1700 2500 q5)))
                                                         have q547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 25 q65) _ (HeckeWeil.Money.payLeaf 25 25 q64)
                                                         have q548 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q5 + q159) _ q547
                                                         have q549 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 25 q64) _ (HeckeWeil.Money.payLeaf 25 25 q65)
                                                         have q550 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q5 + q159) _ q549
                                                         have q551 := HeckeWeil.Money.payZero 17 (HeckeWeil.Money.scale 1700 q5 + q159 + (HeckeWeil.Money.scale 50 q65 + HeckeWeil.Money.scale 25 q64))
                                                         have q552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1700 q5) _ (HeckeWeil.Money.payLeaf 0 17 q49)
                                                         have q553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 q65 + HeckeWeil.Money.scale 25 q64) _ q552
                                                         have q554 := HeckeWeil.Money.payScale 25 32 (HeckeWeil.Money.scale 1700 q5 + q539 + q537) q540 q5 (@HeckeWeil.Money.payLeft 800 _ _ q537 q5
                                                           (@HeckeWeil.Money.payLeft 800 _ q536 q539 q5 (@HeckeWeil.Money.payLeaf 1700 800 q5)))
                                                         have q560 := fun (q531 : q61 = q62) (q532 : q64 = q62) (q533 : q64 ≤ q65) (q534 : 0 < q49) => have q544 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q543
                                                           (HeckeWeil.Money.weakenEq _ _ q531) :); have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q545 (@HeckeWeil.Money.payRight 25 q537 _ _ q64 (@HeckeWeil.Money.payRight 25 _ _ _ q64
                                                           (@HeckeWeil.Money.payLeaf 25 25 q64))) (HeckeWeil.Money.flipEq _ _ q532) :); have q559 := (fun (q535 : q65 < HeckeWeil.Money.scale 32 q5) =>
                                                           have q555 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q537 _ _ q65 q549) q554 q535 :); have q556 := (HeckeWeil.Money.stepTT _ _ _
                                                           (HeckeWeil.Money.payLt _ _ _ _ _ _ q551 q553 q534) q555 :); have q557 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q548 q550 q533) q556 :);
                                                           have q558 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q544 q546) q557 :); (HeckeWeil.Money.crash _ q558 :) :); (HeckeWeil.Money.refuteLt _ _ q559 :)
                                                         let q566 := HeckeWeil.Money.scale 9 q49
                                                         let q567 := q536 + q566 + q537
                                                         have q568 := HeckeWeil.Money.payScale 9 1 q538 q567 q49 (@HeckeWeil.Money.payLeft 9 _ _ q537 q49 (@HeckeWeil.Money.payRight 9 q159 _ q536 q49 (@HeckeWeil.Money.payLeaf 0 9 q49)))
                                                         let q569 := HeckeWeil.Money.scale 3400 q5 + q159 + q537
                                                         have q570 := HeckeWeil.Money.payScale 9 100 q538 q569 q5 (@HeckeWeil.Money.payLeft 900 _ _ q537 q5 (@HeckeWeil.Money.payLeft 900 q536 _ q159 q5
                                                           (@HeckeWeil.Money.payLeaf 2500 900 q5)))
                                                         have q572 := HeckeWeil.Money.payScale 25 100 (HeckeWeil.Money.scale 900 q5 + q159 + q537) q569 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q537 q5 (@HeckeWeil.Money.payLeft 2500 _ _ q159 q5
                                                           (@HeckeWeil.Money.payLeaf 900 2500 q5)))
                                                         have q574 := HeckeWeil.Money.payZero 9 (HeckeWeil.Money.scale 900 q5 + q159 + (HeckeWeil.Money.scale 50 q65 + HeckeWeil.Money.scale 25 q64))
                                                         have q575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 900 q5) _ (HeckeWeil.Money.payLeaf 0 9 q49)
                                                         have q576 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 50 q65 + HeckeWeil.Money.scale 25 q64) _ q575
                                                         have q577 := HeckeWeil.Money.payScale 25 64 (HeckeWeil.Money.scale 900 q5 + q566 + q537) q567 q5 (@HeckeWeil.Money.payLeft 1600 _ _ q537 q5
                                                           (@HeckeWeil.Money.payLeft 1600 _ q536 q566 q5 (@HeckeWeil.Money.payLeaf 900 1600 q5)))
                                                         have q583 := fun (q561 : q61 = q62) (q562 : q64 = q62) (q563 : q64 ≤ q65) (q564 : 0 < q49) => have q571 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q568 q570
                                                           (HeckeWeil.Money.weakenEq _ _ q561) :); have q573 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q572 (@HeckeWeil.Money.payRight 25 q537 _ _ q64 q547) (HeckeWeil.Money.flipEq _ _ q562) :);
                                                           have q582 := (fun (q565 : q65 ≤ HeckeWeil.Money.scale 64 q5) => have q578 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 q537 _ _ q65 q549) q577 q565 :);
                                                           have q579 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q574 q576 q564) q578 :); have q580 := (HeckeWeil.Money.stepLT _ _ _
                                                           (@HeckeWeil.Money.payLe 25 _ _ _ q64 q65 (@HeckeWeil.Money.payRight 25 q537 _ _ q64 q547) (@HeckeWeil.Money.payRight 25 q537 _ _ q65 q549) q563) q579 :);
                                                           have q581 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q571 q573) q580 :); (HeckeWeil.Money.crash _ q581 :) :); (HeckeWeil.Money.refuteLe _ _ q582 :)
                                                         let q610 := HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q69
                                                         let q611 := HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 (Real.log 1) + q610
                                                         let q612 := HeckeWeil.Money.scale 2786746245427199999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q611
                                                         let q613 := HeckeWeil.Money.scale 187277577650135040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q612
                                                         let q614 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q85
                                                         let q615 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q79
                                                         let q616 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q78
                                                         let q617 := q614 + (q615 + q616)
                                                         have q618 := HeckeWeil.Money.payLeaf 419431238860799999999999999999999999999999999999999999999999999999999999999999999999999999999999997890767644445298688 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q82
                                                         have q619 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q88) _ q618
                                                         have q620 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q619)
                                                         let q621 := HeckeWeil.Money.scale 18727757765013504 q68
                                                         let q622 := HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q621
                                                         let q623 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + q622
                                                         let q624 := HeckeWeil.Money.scale 18727757765013504 q74
                                                         let q625 := HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q71
                                                         let q626 := HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q73
                                                         let q627 := q624 + (q625 + q626)
                                                         let q628 := q623 + q627
                                                         let q629 := q628 + (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q630 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q620)
                                                         have q631 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q88
                                                         have q632 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0))) _ q631
                                                         have q633 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 419431658291199999999999999999999999999999999999999999999999999999999999999999999999999999999999997909493274254454784 q82) _ q632
                                                         have q634 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payLeft _ _ _ q617 _ q633)
                                                         have q636 := HeckeWeil.Money.payLeaf 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q82
                                                         let q637 := HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q88
                                                         let q638 := HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)) + q637
                                                         have q639 := HeckeWeil.Money.payLeft _ _ _ q617 _ (HeckeWeil.Money.payLeft _ _ _ q638 _ q636)
                                                         have q640 := HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payRight _ _ _ q613 _ q639)
                                                         let q641 := HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 q82
                                                         let q642 := q641 + q638
                                                         have q643 := HeckeWeil.Money.payScale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 2 (q613 + (q642 + q617) + q629)
                                                           (q613 + (HeckeWeil.Money.scale 419431658291199999999999999999999999999999999999999999999999999999999999999999999999999999999999997909493274254454784 q82 + q638 + q617) + q629) q82 q640
                                                         have q644 := HeckeWeil.Money.payRight _ _ _ q613 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q617 _ q642 q85
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q614 _ _ q85
                                                           (@HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q85)))
                                                         have q646 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q85) _
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ q615 q616 q79
                                                           (@HeckeWeil.Money.payLeaf 0 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q79))
                                                         have q647 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payRight _ _ _ q642 _ q646)
                                                         have q648 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q85
                                                         let q649 := HeckeWeil.Money.scale 0 q79
                                                         have q650 := HeckeWeil.Money.payLeft _ _ _ (q649 + q616) _ q648
                                                         have q651 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payRight _ _ _ q642 _ q650)
                                                         have q652 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q651)
                                                         let q655 := q614 + (q649 + q616)
                                                         let q656 := q642 + q655
                                                         have q657 := HeckeWeil.Money.payLeaf 0 187277577650135040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                         have q658 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q657
                                                         have q659 := HeckeWeil.Money.payLeft _ _ _ q656 _ (HeckeWeil.Money.payLeft _ _ _ q612 _ q658)
                                                         let q660 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q612
                                                         let q661 := q660 + q656
                                                         let q662 := q661 + q629
                                                         have q663 := HeckeWeil.Money.payScale 18727757765013504 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q662
                                                           (q613 + q656 + q629) 1 (HeckeWeil.Money.payLeft _ _ _ q629 _ q659)
                                                         have q664 := HeckeWeil.Money.payLeaf 18727757765013504 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                         have q665 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q664
                                                         have q666 := HeckeWeil.Money.payLeft _ _ _ q656 _ (HeckeWeil.Money.payLeft _ _ _ q612 _ q665)
                                                         have q667 := HeckeWeil.Money.payScale 18727757765013504 1 q662 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 37455515530027008
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q612 + q656 + q629)
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q629 _ q666)
                                                         have q669 := HeckeWeil.Money.payLeaf 18727757765013504 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                         have q670 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q669
                                                         have q671 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q670
                                                         have q672 := HeckeWeil.Money.payRight _ _ _ q661 _ (HeckeWeil.Money.payRight _ _ _ q628 _ q671)
                                                         have q674 := HeckeWeil.Money.payLeaf 18727757765013504 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997853314256871129088
                                                           (Real.log 1)
                                                         have q675 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2786746245427199999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q674)
                                                         have q676 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q675
                                                         have q677 := HeckeWeil.Money.payLeft _ _ _ (q628 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q656 _ q676)
                                                         have q680 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ q623 q627 _
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q622 _
                                                           (@HeckeWeil.Money.payLeaf 0 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _)))
                                                         let q681 := HeckeWeil.Money.scale 18727757765013504 (Real.log 1) + q610
                                                         let q682 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2786746245427199999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q681) + q656
                                                         have q683 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         have q684 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q683
                                                         have q685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q684
                                                         have q686 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q685
                                                         let q687 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + q622
                                                         let q688 := q687 + q627
                                                         have q689 := HeckeWeil.Money.payRight _ _ _ q682 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q686)
                                                         let q690 := q688 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q691 := q682 + q690
                                                         have q692 := HeckeWeil.Money.payScale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 1
                                                           (q682 + (q688 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) q691 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q689
                                                         have q693 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))
                                                         have q694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q693
                                                         have q695 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q694
                                                         have q696 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q695
                                                         have q697 := HeckeWeil.Money.payRight _ _ _ q682 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q696)
                                                         have q699 := HeckeWeil.Money.payLeaf 2786746245427199999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000 10905190400000000000000000000000000000000000000000000000000000000000000000000000000000000000000486866375038058496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q700 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q681 _ q699)
                                                         have q701 := HeckeWeil.Money.payLeft _ _ _ q690 _ (HeckeWeil.Money.payLeft _ _ _ q656 _ q700)
                                                         let q702 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2786757150617599999999999999999999999999999999999999999999999999999999999999999999999999999999999987719131230590058496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q681) + q656
                                                         have q703 := HeckeWeil.Money.payScale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 26 q691 (q702 + q690) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q701
                                                         have q704 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))
                                                         have q705 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q704
                                                         have q706 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q705
                                                         have q707 := HeckeWeil.Money.payRight _ _ _ q702 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q706)
                                                         have q709 := HeckeWeil.Money.payLeaf 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456 4194304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187256298091560960
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q710 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q709
                                                         have q711 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q710
                                                         have q712 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q711
                                                         have q713 := HeckeWeil.Money.payRight _ _ _ q702 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q712)
                                                         let q714 := q688 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419438788607999999999999999999999999999999999999999999999999999999999999999999999999999999999999998227828981010108416
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q715 := HeckeWeil.Money.payScale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 10
                                                           (q702 + (q688 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q702 + q714) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q713
                                                         have q716 := HeckeWeil.Money.payLeaf 18727757765013504 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log 1)
                                                         have q717 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 2786757150617599999999999999999999999999999999999999999999999999999999999999999999999999999999999987719131230590058496 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q716)
                                                         have q718 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q717
                                                         have q719 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payLeft _ _ _ q656 _ q718)
                                                         have q722 := HeckeWeil.Money.payLeft _ _ _ q655 _
                                                           (@HeckeWeil.Money.payRight 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 _ q638 q641 _
                                                           (@HeckeWeil.Money.payLeft 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 _ _ q637 _
                                                           (@HeckeWeil.Money.payLeaf 0 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 _)))
                                                         let q723 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000037453387574169600 (Real.log 1) + q610
                                                         let q724 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2786757150617599999999999999999999999999999999999999999999999999999999999999999999999999999999999987719131230590058496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q723)
                                                         have q725 := HeckeWeil.Money.payLeft _ _ _ q714 _ (HeckeWeil.Money.payRight _ _ _ q724 _ q722)
                                                         have q726 := HeckeWeil.Money.payLeaf 419438788607999999999999999999999999999999999999999999999999999999999999999999999999999999999999998227828981010108416 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q727 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q726
                                                         have q728 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q727
                                                         have q729 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q728
                                                         let q730 := q641 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q637) + q655
                                                         let q731 := q724 + q730
                                                         have q732 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q729)
                                                         let q733 := q688 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q734 := q731 + q733
                                                         have q735 := HeckeWeil.Money.payScale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 1 (q731 + q714) q734
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q732
                                                         have q736 := HeckeWeil.Money.payLeaf 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q737 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0))) _ q736
                                                         have q738 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q737
                                                         have q739 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q738
                                                         have q740 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q688 _ q739)
                                                         have q742 := HeckeWeil.Money.payLeaf 2786757150617599999999999999999999999999999999999999999999999999999999999999999999999999999999999987719131230590058496 838860799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995706632769653972992
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q743 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q723 _ q742)
                                                         have q744 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payLeft _ _ _ q730 _ q743)
                                                         have q745 := HeckeWeil.Money.payScale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 2 q734
                                                           (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3625617950617599999999999999999999999999999999999999999999999999999999999999999999999999999999999983425764000244031488
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q723) + q730 + q733) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q744
                                                         have q746 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000037453387574169600 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log 1)
                                                         have q747 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 3625617950617599999999999999999999999999999999999999999999999999999999999999999999999999999999999983425764000244031488 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q746)
                                                         have q748 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q747
                                                         have q749 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payLeft _ _ _ q730 _ q748)
                                                         let q751 := HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997890769772401156096 (Real.log 1) + q610
                                                         let q752 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3625617950617599999999999999999999999999999999999999999999999999999999999999999999999999999999999983425764000244031488
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q751)
                                                         have q753 := HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 q82
                                                         have q754 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q637) _ q753
                                                         have q755 := HeckeWeil.Money.payRight _ _ _ q752 _ (HeckeWeil.Money.payLeft _ _ _ q655 _ q754)
                                                         have q756 := HeckeWeil.Money.payLeaf 0 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q757 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q82) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q637 _ q756)
                                                         have q758 := HeckeWeil.Money.payRight _ _ _ q752 _ (HeckeWeil.Money.payLeft _ _ _ q655 _ q757)
                                                         have q759 := HeckeWeil.Money.payLeaf 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 q69
                                                         have q760 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997890769772401156096 (Real.log 1)) _ q759
                                                         have q761 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 3625617950617599999999999999999999999999999999999999999999999999999999999999999999999999999999999983425764000244031488 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q760
                                                         have q762 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q761
                                                         let q763 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q82 + q638 + q655
                                                         have q764 := HeckeWeil.Money.payLeft _ _ _ q733 _ (HeckeWeil.Money.payLeft _ _ _ q763 _ q762)
                                                         have q765 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q758) q764
                                                         have q769 := HeckeWeil.Money.payRight _ _ _ q687 _
                                                           (@HeckeWeil.Money.payRight 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 _ _ q624 q73
                                                           (@HeckeWeil.Money.payRight 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 _ q626 q625 q73
                                                           (@HeckeWeil.Money.payLeaf 0 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q73)))
                                                         have q770 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q769
                                                         let q771 := HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997890769772401156096
                                                           (Real.log 1) + HeckeWeil.Money.scale 838860799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995725360527418986496 q69
                                                         let q772 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3625617950617599999999999999999999999999999999999999999999999999999999999999999999999999999999999983425764000244031488
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q771)
                                                         let q773 := q772 + q763
                                                         let q774 := HeckeWeil.Money.scale 0 q73
                                                         let q775 := q625 + q774
                                                         let q776 := q624 + q775
                                                         let q777 := q687 + q776 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q778 := q773 + q777
                                                         have q779 := HeckeWeil.Money.payScale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592 1000000 q778 (q773 + q733) q73
                                                           (HeckeWeil.Money.payRight _ _ _ q773 _ q770)
                                                         have q780 := HeckeWeil.Money.payRight _ _ _ q772 _
                                                           (@HeckeWeil.Money.payLeft 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 _ _ q655 q82
                                                           (@HeckeWeil.Money.payLeft 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 _ _ q638 q82
                                                           (@HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 q82)))
                                                         let q781 := HeckeWeil.Money.scale 419431238860799999999999999999999999999999999999999999999999999999999999999999999999999999999999997890767644445298688 q82
                                                         let q782 := q781 + q638
                                                         have q783 := HeckeWeil.Money.payScale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592 1000001 q778
                                                           (q772 + (q782 + q655) + q777) q82 (HeckeWeil.Money.payLeft _ _ _ q777 _ q780)
                                                         have q785 := HeckeWeil.Money.payRight _ _ _ q782 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q614 q78
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ q616 q649 q78
                                                           (@HeckeWeil.Money.payLeaf 0 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q78)))
                                                         have q786 := HeckeWeil.Money.payLeft _ _ _ q777 _ (HeckeWeil.Money.payRight _ _ _ q772 _ q785)
                                                         have q787 := HeckeWeil.Money.payLeaf 0 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))
                                                         have q788 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payLeft _ _ _ q622 _ q787)
                                                         have q789 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q788
                                                         let q790 := HeckeWeil.Money.scale 0 q78
                                                         have q791 := HeckeWeil.Money.payRight _ _ _ (q772 + (q782 + (q614 + (q649 + q790)))) _ q789
                                                         have q792 := HeckeWeil.Money.payRight _ _ _ q782 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q614 q79
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q649 q615 q790 q79
                                                           (@HeckeWeil.Money.payLeaf 0 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q79)))
                                                         have q793 := HeckeWeil.Money.payLeft _ _ _ (q623 + q776 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payRight _ _ _ q772 _ q792)
                                                         let q795 := HeckeWeil.Money.scale 0 q74 + q775
                                                         have q796 := HeckeWeil.Money.payLeaf 0 18727757765013504 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have q797 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))) _ (HeckeWeil.Money.payLeft _ _ _ q621 _ q796)
                                                         have q798 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q795 _ q797)
                                                         let q799 := q614 + (q615 + q790)
                                                         let q800 := q782 + q799
                                                         let q801 := q772 + q800
                                                         have q802 := HeckeWeil.Money.payLeft _ _ _ q775 _ (HeckeWeil.Money.payLeaf 0 18727757765013504 q74)
                                                         have q803 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q623 _ q802)
                                                         have q804 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q801 _ q798) (HeckeWeil.Money.payRight _ _ _ q801 _ q803)
                                                         have q805 := HeckeWeil.Money.payLeaf 18727757765013504 18727757765013504 q68
                                                         have q806 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q805
                                                         have q807 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))) _ q806
                                                         have q808 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q795 _ q807)
                                                         have q811 := HeckeWeil.Money.payLeaf 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q812 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q811
                                                         have q813 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q812
                                                         have q814 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)))) _ q813
                                                         let q815 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 37455515530027008 q68)
                                                         let q816 := q815 + q795
                                                         have q817 := HeckeWeil.Money.payRight _ _ _ q801 _ (HeckeWeil.Money.payRight _ _ _ q816 _ q814)
                                                         let q818 := q816 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q819 := q801 + q818
                                                         have q820 := HeckeWeil.Money.payScale 102401023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999521624190165661 4096 q819
                                                           (q801 + (q816 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 838869188607999999999999999999999999999999999999999999999999999999999999999999999999999999999999996081145365837094912
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q817
                                                         have q821 := HeckeWeil.Money.payLeaf 3625617950617599999999999999999999999999999999999999999999999999999999999999999999999999999999999983425764000244031488 1947872278527999999999999999999999999999999999999999999999999999999999999999999999999999999999999990900335345331203542
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q822 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q771 _ q821)
                                                         have q823 := HeckeWeil.Money.payLeft _ _ _ q818 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q822)
                                                         let q824 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5573490229145599999999999999999999999999999999999999999999999999999999999999999999999999999999999974326099345575235030
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q771) + q800
                                                         let q825 := q824 + q818
                                                         have q826 := HeckeWeil.Money.payScale 102401023999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999521624190165661 19022 q819 q825 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q823
                                                         let q827 := q816 + (HeckeWeil.Money.scale 37455515530027008 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q828 := q824 + q827
                                                         have q829 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 4096 q828 q825 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0))
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ q818 q824 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q816 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ _ _ q705)))
                                                         have q830 := HeckeWeil.Money.payLeaf 5573490229145599999999999999999999999999999999999999999999999999999999999999999999999999999999999974326099345575235030 1842278400000000000000000000000000000000000000000000000000000000000000000000000000000000000000082249220189581866
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q831 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q771 _ q830)
                                                         have q832 := HeckeWeil.Money.payLeft _ _ _ q827 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q831)
                                                         let q833 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5573492071423999999999999999999999999999999999999999999999999999999999999999999999999999999999999974408348565764816896
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q771) + q800
                                                         have q834 := HeckeWeil.Money.payScale 102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004571686965126 17991 q828 (q833 + q827) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q832
                                                         have q838 := HeckeWeil.Money.payRight _ _ _ q815 _
                                                           (@HeckeWeil.Money.payRight 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 _ q775 q624 q71
                                                           (@HeckeWeil.Money.payLeft 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 _ q625 q774 q71
                                                           (@HeckeWeil.Money.payLeaf 0 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q71)))
                                                         have q839 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q838
                                                         have q840 := HeckeWeil.Money.payLeaf 0 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q73
                                                         have q841 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q71) _ q840
                                                         have q842 := HeckeWeil.Money.payRight _ _ _ q815 _ (HeckeWeil.Money.payRight _ _ _ q624 _ q841)
                                                         have q843 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q842
                                                         have q845 := HeckeWeil.Money.payLeaf 3056909671423999999999999999999999999999999999999999999999999999999999999999999999999999999999999987176083710212816896 2516582399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q846 := HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997890769772401156096
                                                           (Real.log 1) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 q69
                                                         have q847 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q845)
                                                         let q848 := q815 + (q624 + (HeckeWeil.Money.scale 0 q71 + q626)) + (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q849 := HeckeWeil.Money.payLeft _ _ _ q848 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q847)
                                                         let q850 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3056909671423999999999999999999999999999999999999999999999999999999999999999999999999999999999999987176083710212816896
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q846) + q800
                                                         have q851 := HeckeWeil.Money.payScale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 6 (q850 + q848)
                                                           (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5573492071423999999999999999999999999999999999999999999999999999999999999999999999999999999999999974408348565764816896
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q846) + q800 + q848) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q849
                                                         have q852 := HeckeWeil.Money.payLeaf 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q69
                                                         have q853 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997890769772401156096 (Real.log 1)) _ q852
                                                         have q854 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 5573492071423999999999999999999999999999999999999999999999999999999999999999999999999999999999999974408348565764816896 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q853
                                                         have q855 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q854
                                                         have q856 := HeckeWeil.Money.payLeft _ _ _ q848 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q855)
                                                         have q857 := HeckeWeil.Money.payRight _ _ _ q815 _
                                                           (@HeckeWeil.Money.payRight 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 _ _ q624 q71
                                                           (@HeckeWeil.Money.payLeft 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 _ q625 q626 q71
                                                           (@HeckeWeil.Money.payLeaf 0 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997872044142592000000 q71)))
                                                         have q858 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q857
                                                         have q860 := HeckeWeil.Money.payLeaf 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 18727757765013504 q69
                                                         have q861 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997890769772401156096 (Real.log 1)) _ q860
                                                         have q862 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 3056909671423999999999999999999999999999999999999999999999999999999999999999999999999999999999999987176083710212816896 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ q861
                                                         have q863 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q862
                                                         let q864 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) + q621) + q627 + (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q865 := HeckeWeil.Money.payLeft _ _ _ q864 _ (HeckeWeil.Money.payLeft _ _ _ q800 _ q863)
                                                         let q868 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3056909671423999999999999999999999999999999999999999999999999999999999999999999999999999999999999987176083710212816896
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q751)
                                                         have q869 := HeckeWeil.Money.payRight _ _ _ q868 _
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ q782 q799 q88
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ q638 q781 q88 q632))
                                                         let q870 := q781 + (HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q88)
                                                         let q871 := q870 + q799
                                                         have q872 := HeckeWeil.Money.payLeaf 3056909671423999999999999999999999999999999999999999999999999999999999999999999999999999999999999987176083710212816896 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q873 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q751 _ q872)
                                                         have q874 := HeckeWeil.Money.payLeft _ _ _ q864 _ (HeckeWeil.Money.payLeft _ _ _ q871 _ q873)
                                                         let q875 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3056910090854399999999999999999999999999999999999999999999999999999999999999999999999999999999999987194809340021972992
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q751)
                                                         have q876 := HeckeWeil.Money.payScale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 1 (q868 + q871 + q864)
                                                           (q875 + q871 + q864) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q874
                                                         have q877 := HeckeWeil.Money.payRight _ _ _ q870 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q614 q78
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q790 q616 q615 q78
                                                           (@HeckeWeil.Money.payLeaf 0 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q78)))
                                                         have q878 := HeckeWeil.Money.payLeft _ _ _ q864 _ (HeckeWeil.Money.payRight _ _ _ q875 _ q877)
                                                         have q880 := HeckeWeil.Money.payLeaf 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997872042014636142592 18727757765013504
                                                           (Real.log 1)
                                                         have q881 := HeckeWeil.Money.payRight _ _ _
                                                           (HeckeWeil.Money.scale 3056910090854399999999999999999999999999999999999999999999999999999999999999999999999999999999999987194809340021972992 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q880)
                                                         have q882 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q881
                                                         let q883 := q870 + q617
                                                         have q884 := HeckeWeil.Money.payLeft _ _ _ q864 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q882)
                                                         have q885 := HeckeWeil.Money.payLeaf 3056910090854399999999999999999999999999999999999999999999999999999999999999999999999999999999999987194809340021972992 37455515530027008 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q886 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q885)
                                                         have q887 := HeckeWeil.Money.payLeft _ _ _ q864 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q886)
                                                         let q888 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3056910090854399999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q611) + q883
                                                         have q889 := HeckeWeil.Money.payScale 18727757765013504 2 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3056910090854399999999999999999999999999999999999999999999999999999999999999999999999999999999999987194809340021972992
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q611) + q883 + q864) (q888 + q864) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q887
                                                         have q890 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18727757765013504 (Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 419434594303999999999999999999999999999999999999999999999999999999999999999999999999999999999999998040572682918547456
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 419430399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997853316384826986496
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 18727757765013504 _ q623 q627 _ q797)
                                                         have q891 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q889 (HeckeWeil.Money.payRight _ _ _ q888 _ q890)
                                                         have q894 := HeckeWeil.Money.payLeaf 2786746245427199999999999999999999999999999999999999999999999999999999999999999999999999999999999987232264855552000000 270163845427200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q895 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 18727757765013504
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q894)
                                                         have q896 := HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payLeft _ _ _ q883 _ q895)
                                                         let q897 := q660 + q883 + q629
                                                         have q898 := HeckeWeil.Money.payScale 27016384542720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q897 (q888 + q629)
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q896
                                                         have q905 := fun (q584 : q88 = q89 → q85 = q87 → q79 = q86 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0) → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0) → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1 → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q82 = q84 → q81 = q83 → q78 = q80 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) → q71 ≤ q73 → q70 < q71 → q88 < q90 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q585 : q68 ≤ q69)
                                                           (q586 : q70 < q71) (q587 : q71 ≤ q73) (q588 : q68 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q74) (q589 : q78 = q80) (q590 : q81 = q83) (q591 : q82 = q84)
                                                           (q592 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q74)
                                                           (q593 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                           (q594 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q595 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q596 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q597 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q598 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (q599 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) (q600 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
                                                           (q601 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q602 : Real.log 1 = 0) (q603 : Real.log (Real.exp
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                           (q604 : HeckeWeil.Money.scale 1
                                                           (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                           (q605 : q79 = q86) (q606 : q85 = q87) (q607 : q88 = q89) (q608 : @LT.lt ℝ _ 0 1) => have q635 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q630 (HeckeWeil.Money.payLeft _ _ _ q629 _ q634)
                                                           (HeckeWeil.Money.flipEq _ _ q607) :); have q645 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q643 (HeckeWeil.Money.payLeft _ _ _ q629 _ q644) (HeckeWeil.Money.flipEq _ _ q606) :);
                                                           have q653 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q647) q652 (HeckeWeil.Money.weakenEq _ _ q605) :);
                                                           have q654 := (HeckeWeil.Money.stepLL _ _ _ q635 (HeckeWeil.Money.stepLL _ _ _ q645 q653) :); have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q663 q667
                                                           (@HeckeWeil.Money.flipEq _ _ q604) :); have q673 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q666) q672 (@HeckeWeil.Money.flipEq _ _ q603) :);
                                                           have q678 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q677
                                                           (@HeckeWeil.Money.payZero 419430819430399999999999999999999999999999999999999999999999999999999999999999999999999999999999997853314256871129088 _)
                                                           (HeckeWeil.Money.weakenEq _ _ q602) :); have q679 := (HeckeWeil.Money.stepLL _ _ _ q668 (HeckeWeil.Money.stepLL _ _ _ q673 q678) :); have q698 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q682 _ q680) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q692 q697) (@HeckeWeil.Money.weakenEq _ _ q599) :);
                                                           have q708 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q697 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q703 q707) (@HeckeWeil.Money.weakenEq _ _ q598) :);
                                                           have q720 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q702 _
                                                           (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ q688 _
                                                           (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 _ _ _ _ q685)))
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q715 q719) (@HeckeWeil.Money.weakenEq _ _ q597) :); have q721 := (HeckeWeil.Money.stepLL _ _ _ q698 (HeckeWeil.Money.stepLL _ _ _ q708 q720) :);
                                                           have q741 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q725 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q735 q740) (@HeckeWeil.Money.weakenEq _ _ q596) :);
                                                           have q750 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q740 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q745 q749) (@HeckeWeil.Money.weakenEq _ _ q595) :);
                                                           have q766 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q733 _ q755) q765 (HeckeWeil.Money.weakenEq _ _ q591) :);
                                                           have q767 := (HeckeWeil.Money.stepLL _ _ _ q741 (HeckeWeil.Money.stepLL _ _ _ q750 q766) :); have q768 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q654 q679)
                                                           (HeckeWeil.Money.stepLL _ _ _ q721 q767) :); have q784 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q779 q783 (HeckeWeil.Money.weakenEq _ _ q590) :);
                                                           have q794 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q786 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q791 q793) (HeckeWeil.Money.weakenEq _ _ q589) :);
                                                           have q809 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q804 (HeckeWeil.Money.payRight _ _ _ q801 _ q808) (@HeckeWeil.Money.flipEq q68 _ q588) :);
                                                           have q810 := (HeckeWeil.Money.stepLL _ _ _ q784 (HeckeWeil.Money.stepLL _ _ _ q794 q809) :); have q835 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 18727757765013504 _ q827 q833 _ (@HeckeWeil.Money.payRight 18727757765013504 _ _ q816 _ q671)) (@HeckeWeil.Money.payRight 18727757765013504 _ _ q833 q74
                                                           (@HeckeWeil.Money.payLeft 18727757765013504 q816 _ _ q74 (@HeckeWeil.Money.payRight 18727757765013504 q795 q776 q815 q74 q802))) q592 :); have q836 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.payLe _ _ _ _ _ _ q829 q834 q593) q835 :); have q837 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q820 q826 q594) q836 :);
                                                           have q844 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q833 _ q839) (HeckeWeil.Money.payRight _ _ _ q833 _ q843) q587 :);
                                                           have q859 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q851 q856) (HeckeWeil.Money.payRight _ _ _ q850 _ q858) q586 :);
                                                           have q866 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 18727757765013504 _ _ q850 q68 (@HeckeWeil.Money.payLeft 18727757765013504 _ _ _ q68
                                                           (@HeckeWeil.Money.payLeft 18727757765013504 _ q815 q627 q68 q807))) q865 q585 :); have q867 := (HeckeWeil.Money.stepLT _ _ _ q844 (HeckeWeil.Money.stepTL _ _ _ q859 q866) :);
                                                           have q899 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q898
                                                           (@HeckeWeil.Money.payScale 27016384542720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q897 _ _
                                                           (@HeckeWeil.Money.payLeft 187277577650135040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q629 _
                                                           (@HeckeWeil.Money.payLeft 187277577650135040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q660 q613 q883 _
                                                           (HeckeWeil.Money.payLeft _ _ _ q612 _ q658)))) q600 :); have q904 := (fun (q609 : q88 < q90) => have q879 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q864 _ q869) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q876 q878) q609 :);
                                                           have q892 := (q584 q607 q606 q605 q602 q599 q598 q597 q596 q595 q591 q590 q589 q601 q594 q593 q587 q586 q609 :); have q893 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                           (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q498 2) q608 q892 :);
                                                           have q900 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q884 q891 q893) q899 :); have q901 := (HeckeWeil.Money.stepTT _ _ _ q867
                                                           (HeckeWeil.Money.stepTT _ _ _ q879 q900) :); have q902 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q810 q837) q901 :); (HeckeWeil.Money.crash _
                                                           (HeckeWeil.Money.stepLT _ _ _ q768 q902) :) :); (HeckeWeil.Money.refuteLt _ _ q904 :)
                                                         let q925 := HeckeWeil.Money.scale 24199168000000 q69
                                                         let q926 := HeckeWeil.Money.scale 24199192199168 (Real.log 1) + q925
                                                         let q927 := HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 169576591498124 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q926
                                                         let q928 := HeckeWeil.Money.scale 24199168 q85
                                                         let q929 := q928 + HeckeWeil.Money.scale 24199168 q79
                                                         have q930 := HeckeWeil.Money.payLeaf 24199216398336 24199168 q82
                                                         have q931 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q930
                                                         have q932 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 q88 + q929) _ q931
                                                         let q933 := HeckeWeil.Money.scale 24199168 q78
                                                         let q934 := HeckeWeil.Money.scale 24199168000000 q73
                                                         let q935 := HeckeWeil.Money.scale 24199168000000 q71 + q934
                                                         let q936 := q933 + HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0)) + q935 + (HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q937 := HeckeWeil.Money.payLeft _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q927 _ q932)
                                                         have q938 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199240597504 q82 + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
                                                           (@HeckeWeil.Money.payLeft 24199168 _ _ q929 q88 (@HeckeWeil.Money.payLeaf 24199168 24199168 q88))
                                                         have q939 := HeckeWeil.Money.payLeft _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q927 _ q938)
                                                         let q941 := HeckeWeil.Money.scale 48398336 q88
                                                         let q942 := q941 + q929
                                                         have q943 := HeckeWeil.Money.payLeaf 24199192199168 48398336 q82
                                                         have q944 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q943
                                                         have q945 := HeckeWeil.Money.payRight _ _ _ q927 _ (HeckeWeil.Money.payLeft _ _ _ q942 _ q944)
                                                         let q946 := HeckeWeil.Money.scale 24199192199168 q82
                                                         let q947 := q946 + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q948 := HeckeWeil.Money.payScale 24199168 2 (q927 + (q947 + q942) + q936) (q927 + (HeckeWeil.Money.scale 24199240597504 q82 + HeckeWeil.Money.scale 24199168000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)) + q942) + q936) q82 (HeckeWeil.Money.payLeft _ _ _ q936 _ q945)
                                                         have q949 := HeckeWeil.Money.payRight _ _ _ q947 _ (@HeckeWeil.Money.payRight 24199168 q929 _ q941 q85 (@HeckeWeil.Money.payLeft 24199168 q928 _ _ q85
                                                           (@HeckeWeil.Money.payLeaf 24199168 24199168 q85)))
                                                         have q950 := HeckeWeil.Money.payLeft _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q927 _ q949)
                                                         have q952 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 q85) _ (HeckeWeil.Money.payLeaf 0 24199168 q79)
                                                         have q953 := HeckeWeil.Money.payRight _ _ _ q947 _ (HeckeWeil.Money.payRight _ _ _ q941 _ q952)
                                                         have q954 := HeckeWeil.Money.payLeft _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q927 _ q953)
                                                         have q955 := HeckeWeil.Money.payRight _ _ _ q947 _ (@HeckeWeil.Money.payRight 24199168 _ _ q941 q85 (@HeckeWeil.Money.payLeft 24199168 q928 _ q649 q85
                                                           (@HeckeWeil.Money.payLeaf 24199168 24199168 q85)))
                                                         have q956 := HeckeWeil.Money.payLeft _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q927 _ q955)
                                                         let q958 := q941 + (q928 + q649)
                                                         let q959 := q947 + q958
                                                         have q960 := HeckeWeil.Money.payLeaf 0 24199192199168 (Real.log 1)
                                                         have q961 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 169576591498124 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q925 _ q960)
                                                         have q962 := HeckeWeil.Money.payLeft _ _ _ q936 _ (HeckeWeil.Money.payLeft _ _ _ q959 _ q961)
                                                         have q965 := HeckeWeil.Money.payLeaf 0 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))
                                                         have q966 := HeckeWeil.Money.payLeft _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q933 _ q965)
                                                         have q967 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ q966
                                                         let q968 := HeckeWeil.Money.scale 0 (Real.log 1) + q925
                                                         let q969 := HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 169576591498124 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q968 + q959
                                                         let q970 := q933 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))
                                                         let q971 := q970 + q935
                                                         have q972 := HeckeWeil.Money.payLeaf 24199168 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         have q973 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q972
                                                         have q974 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q973
                                                         have q975 := HeckeWeil.Money.payRight _ _ _ q969 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q974)
                                                         let q976 := q971 + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q977 := q969 + q976
                                                         have q978 := HeckeWeil.Money.payScale 24199168 1 (q969 + (q971 + (HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) q977 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q975
                                                         have q979 := HeckeWeil.Money.payLeaf 24199168 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0))
                                                         have q980 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q979
                                                         have q981 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q980
                                                         have q982 := HeckeWeil.Money.payRight _ _ _ q969 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q981)
                                                         have q984 := HeckeWeil.Money.payLeaf 169576591498124 629178368 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q985 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6095395874531 1) _ q984
                                                         have q986 := HeckeWeil.Money.payLeft _ _ _ q959 _ (HeckeWeil.Money.payLeft _ _ _ q968 _ q985)
                                                         let q987 := HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 169577220676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q968 + q959
                                                         have q988 := HeckeWeil.Money.payScale 24199168 26 q977 (q987 + q976) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q976 _ q986)
                                                         have q989 := HeckeWeil.Money.payLeaf 24199168 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))
                                                         have q990 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199409991680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))) _ q989
                                                         have q991 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q990
                                                         have q992 := HeckeWeil.Money.payRight _ _ _ q987 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q991)
                                                         have q994 := HeckeWeil.Money.payLeaf 24199409991680 241991680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q995 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q994
                                                         have q996 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q995
                                                         have q997 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q996
                                                         have q998 := HeckeWeil.Money.payRight _ _ _ q987 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q997)
                                                         let q999 := q971 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199651983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q1000 := HeckeWeil.Money.payScale 24199168 10 (q987 + (q971 + (HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q987 + q999) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q998
                                                         have q1001 := HeckeWeil.Money.payLeft _ _ _ q925 _ (HeckeWeil.Money.payLeaf 0 24199168 (Real.log 1))
                                                         have q1002 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 169577220676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1001
                                                         have q1003 := HeckeWeil.Money.payLeft _ _ _ q999 _ (HeckeWeil.Money.payLeft _ _ _ q959 _ q1002)
                                                         let q1005 := HeckeWeil.Money.scale 24199168 (Real.log 1) + q925
                                                         let q1006 := HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 169577220676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1005
                                                         have q1007 := HeckeWeil.Money.payRight _ _ _ q1006 _ (@HeckeWeil.Money.payLeft 24199168000000 _ q947 q958 _ (@HeckeWeil.Money.payRight 24199168000000 _ _ q946 _
                                                           (@HeckeWeil.Money.payLeaf 0 24199168000000 _)))
                                                         have q1008 := HeckeWeil.Money.payLeaf 24199651983360 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q1009 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1008
                                                         have q1010 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q1009
                                                         have q1011 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q1010
                                                         let q1012 := q946 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q958
                                                         let q1013 := q1006 + q1012
                                                         have q1014 := HeckeWeil.Money.payRight _ _ _ q1013 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q1011)
                                                         let q1015 := q971 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 48398819983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1016 := q1013 + q1015
                                                         have q1017 := HeckeWeil.Money.payScale 24199168000000 1 (q1013 + q999) q1016 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1014
                                                         have q1018 := HeckeWeil.Money.payLeaf 24199168000000 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q1019 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398819983360 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1018
                                                         have q1020 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q1019
                                                         have q1021 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q1020
                                                         have q1022 := HeckeWeil.Money.payRight _ _ _ q1013 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q1021)
                                                         have q1024 := HeckeWeil.Money.payLeaf 169577220676492 48398336000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1025 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6095395874531 1) _ q1024
                                                         have q1026 := HeckeWeil.Money.payLeft _ _ _ q1012 _ (HeckeWeil.Money.payLeft _ _ _ q1005 _ q1025)
                                                         have q1027 := HeckeWeil.Money.payScale 24199168000000 2 q1016 (HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 217975556676492 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q1005 + q1012 + q1015) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1015 _ q1026)
                                                         have q1028 := HeckeWeil.Money.payLeaf 24199168 24199168000000 (Real.log 1)
                                                         have q1029 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 217975556676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                           (HeckeWeil.Money.payLeft _ _ _ q925 _ q1028)
                                                         have q1030 := HeckeWeil.Money.payLeft _ _ _ q1015 _ (HeckeWeil.Money.payLeft _ _ _ q1012 _ q1029)
                                                         let q1034 := HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 217975556676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q926
                                                         have q1035 := HeckeWeil.Money.payLeaf 24199168 24199168000000 q82
                                                         have q1036 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q1035
                                                         have q1037 := HeckeWeil.Money.payRight _ _ _ q1034 _ (HeckeWeil.Money.payLeft _ _ _ q958 _ q1036)
                                                         have q1038 := HeckeWeil.Money.payLeaf 0 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         have q1039 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 q82) _ q1038
                                                         have q1040 := HeckeWeil.Money.payRight _ _ _ q1034 _ (HeckeWeil.Money.payLeft _ _ _ q958 _ q1039)
                                                         let q1041 := HeckeWeil.Money.scale 24199168 q82 + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q958
                                                         have q1042 := HeckeWeil.Money.payLeaf 24199168000000 24199168000000 q69
                                                         have q1043 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199192199168 (Real.log 1)) _ q1042
                                                         have q1044 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 217975556676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1043
                                                         have q1045 := HeckeWeil.Money.payLeft _ _ _ q1015 _ (HeckeWeil.Money.payLeft _ _ _ q1041 _ q1044)
                                                         have q1046 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1015 _ q1040) q1045
                                                         have q1048 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 48398819983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                           (@HeckeWeil.Money.payRight 24199168000000 _ q935 q970 q73 (@HeckeWeil.Money.payRight 24199168000000 q774 q934 _ q73 (@HeckeWeil.Money.payLeaf 0 24199168000000 q73)))
                                                         let q1049 := HeckeWeil.Money.scale 24199192199168 (Real.log 1) + HeckeWeil.Money.scale 48398336000000 q69
                                                         let q1050 := HeckeWeil.Money.scale 6095395874531 1 + HeckeWeil.Money.scale 217975556676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1049
                                                         let q1051 := q1050 + q1041
                                                         let q1052 := HeckeWeil.Money.scale 24199168000000 q71 + q774
                                                         let q1053 := q970 + q1052 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 48398819983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1054 := q1051 + q1053
                                                         have q1055 := HeckeWeil.Money.payScale 24199168 1000000 q1054 (q1051 + q1015) q73 (HeckeWeil.Money.payRight _ _ _ q1051 _ q1048)
                                                         have q1056 := HeckeWeil.Money.payLeaf 24199168 24199192199168 q82
                                                         have q1057 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q1056
                                                         have q1058 := HeckeWeil.Money.payRight _ _ _ q1050 _ (HeckeWeil.Money.payLeft _ _ _ q958 _ q1057)
                                                         let q1059 := HeckeWeil.Money.scale 24199216398336 q82 + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                         let q1060 := q1050 + (q1059 + q958)
                                                         have q1061 := HeckeWeil.Money.payScale 24199168 1000001 q1054 (q1060 + q1053) q82 (HeckeWeil.Money.payLeft _ _ _ q1053 _ q1058)
                                                         have q1063 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 48398819983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 24199168 _ q970 q1052 q78
                                                           (@HeckeWeil.Money.payLeft 24199168 q790 q933 _ q78 (@HeckeWeil.Money.payLeaf 0 24199168 q78)))
                                                         have q1064 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 48398819983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 24199168 _ _ q1052 _
                                                           (@HeckeWeil.Money.payRight 24199168 _ _ q790 _ q965))
                                                         have q1065 := HeckeWeil.Money.payRight _ _ _ q1059 _ (@HeckeWeil.Money.payRight 24199168 _ q929 q941 q79 (@HeckeWeil.Money.payRight 24199168 q649 _ q928 q79
                                                           (HeckeWeil.Money.payLeaf 0 24199168 q79)))
                                                         let q1066 := q790 + HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0))
                                                         let q1067 := q1066 + q1052
                                                         let q1068 := q1067 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 48398819983360 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q1069 := HeckeWeil.Money.payLeft _ _ _ q1068 _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1065)
                                                         have q1070 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1060 _ q1064) q1069
                                                         let q1072 := q1059 + q942
                                                         have q1073 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 217975556676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6095395874531 1)
                                                         have q1074 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payLeft _ _ _ q1049 _ q1073)
                                                         let q1075 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 217975556676492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1049 + q1072 + q1068
                                                         have q1076 := HeckeWeil.Money.payScale 879439601 6931 q1075 (q1050 + q1072 + q1068) 1 (HeckeWeil.Money.payLeft _ _ _ q1068 _ q1074)
                                                         have q1077 := HeckeWeil.Money.payLeaf 217975556676492 8794396010000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1078 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1077
                                                         have q1079 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payLeft _ _ _ q1049 _ q1078)
                                                         let q1080 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 226769952686492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1049 + q1072
                                                         let q1081 := q1080 + q1068
                                                         have q1082 := HeckeWeil.Money.payScale 879439601 10000 q1075 q1081 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1068 _ q1079)
                                                         have q1084 := HeckeWeil.Money.payLeaf 24199409991680 24199409991680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q1085 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1084
                                                         have q1086 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0))) _ q1085
                                                         have q1087 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0))) _ q1086
                                                         have q1088 := HeckeWeil.Money.payRight _ _ _ q1080 _ (HeckeWeil.Money.payRight _ _ _ q1067 _ q1087)
                                                         let q1089 := q1067 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 48398336 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1090 := q1080 + q1089
                                                         have q1091 := HeckeWeil.Money.payScale 5908059080 4096 q1090 q1081 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q1088
                                                         have q1092 := HeckeWeil.Money.payLeaf 226769952686492 112383099819760 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1093 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1092
                                                         have q1094 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payLeft _ _ _ q1049 _ q1093)
                                                         let q1095 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 339153052506252 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1049 + q1072
                                                         let q1096 := q1095 + q1089
                                                         have q1097 := HeckeWeil.Money.payScale 5908059080 19022 q1090 q1096 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1089 _ q1094)
                                                         let q1101 := q1067 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1102 := q1095 + q1101
                                                         have q1103 := HeckeWeil.Money.payScale 5908 4096 q1102 q1096 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (@HeckeWeil.Money.payRight 24199168 _ q1089 q1095 _
                                                           (@HeckeWeil.Money.payRight 24199168 _ _ q1067 _ (@HeckeWeil.Money.payRight 24199168 _ _ _ _ q990)))
                                                         have q1104 := HeckeWeil.Money.payLeaf 339153052506252 106290828 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1105 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1104
                                                         have q1106 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payLeft _ _ _ q1049 _ q1105)
                                                         let q1107 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 339153158797080 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1049 + q1072
                                                         have q1108 := HeckeWeil.Money.payScale 5908 17991 q1102 (q1107 + q1101) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1101 _ q1106)
                                                         have q1110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                           (@HeckeWeil.Money.payRight 24199168000000 _ q1052 q1066 q71 (@HeckeWeil.Money.payLeft 24199168000000 _ _ q774 q71 (@HeckeWeil.Money.payLeaf 0 24199168000000 q71)))
                                                         have q1111 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q71) _ (HeckeWeil.Money.payLeaf 0 24199168000000 q73)
                                                         have q1112 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (HeckeWeil.Money.payRight _ _ _ q1066 _ q1111)
                                                         have q1114 := HeckeWeil.Money.payLeaf 193958150797080 145195008000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1115 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1114
                                                         have q1116 := HeckeWeil.Money.payLeft _ _ _ q1072 _ (HeckeWeil.Money.payLeft _ _ _ q926 _ q1115)
                                                         let q1117 := q1066 + (HeckeWeil.Money.scale 0 q71 + q934) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1118 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 193958150797080 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q926
                                                         let q1119 := q1118 + q1072
                                                         have q1120 := HeckeWeil.Money.payScale 24199168000000 6 (q1119 + q1117) (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 339153158797080 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q926 + q1072 + q1117) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1117 _ q1116)
                                                         have q1121 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1120 (@HeckeWeil.Money.payLeft 24199168000000 _ q1107 q1117 q69 (@HeckeWeil.Money.payLeft 24199168000000 _ _ q1072 q69
                                                           (@HeckeWeil.Money.payRight 24199168000000 q926 q1049 _ q69 q1043)))
                                                         have q1122 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _
                                                           (@HeckeWeil.Money.payRight 24199168000000 _ q935 q1066 q71 (@HeckeWeil.Money.payLeft 24199168000000 _ _ q934 q71 (@HeckeWeil.Money.payLeaf 0 24199168000000 q71)))
                                                         have q1124 := HeckeWeil.Money.payRight _ _ _ q1118 _ (@HeckeWeil.Money.payRight 24199168 _ q942 q1059 q88 (@HeckeWeil.Money.payLeft 24199168 _ q941 q929 q88
                                                           (@HeckeWeil.Money.payLeaf 24199168 24199168 q88)))
                                                         let q1125 := q1066 + q935 + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1126 := q1059 + (HeckeWeil.Money.scale 24199168 q88 + q929)
                                                         have q1127 := HeckeWeil.Money.payLeaf 193958150797080 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1127
                                                         have q1129 := HeckeWeil.Money.payLeft _ _ _ q1126 _ (HeckeWeil.Money.payLeft _ _ _ q926 _ q1128)
                                                         let q1130 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 193958174996248 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q926 + q1126
                                                         have q1131 := HeckeWeil.Money.payScale 24199168 1 (q1118 + q1126 + q1125) (q1130 + q1125) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1125 _ q1129)
                                                         have q1132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + HeckeWeil.Money.scale 24199168 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) + (HeckeWeil.Money.scale 24199168 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) + (HeckeWeil.Money.scale 24199409991680 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 24199168000000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))) _ (@HeckeWeil.Money.payLeft 24199168 q1066 _ q935 q78
                                                           (@HeckeWeil.Money.payLeft 24199168 q790 q933 _ q78 (@HeckeWeil.Money.payLeaf 0 24199168 q78)))
                                                         have q1133 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1131 (HeckeWeil.Money.payRight _ _ _ q1130 _ q1132)
                                                         have q1135 := HeckeWeil.Money.payLeaf 169576591498124 24381583498124 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1135
                                                         have q1137 := HeckeWeil.Money.payLeft _ _ _ q1126 _ (HeckeWeil.Money.payLeft _ _ _ q926 _ q1136)
                                                         have q1138 := HeckeWeil.Money.payScale 6095395874531 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 169576591498124 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + q926 + q1126 + q936) (q1130 + q936) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q936 _ q1137)
                                                         have q1139 := HeckeWeil.Money.payLeft _ _ _ q936 _ (@HeckeWeil.Money.payLeft 6095395874531 _ q927 q1126 _ (@HeckeWeil.Money.payLeft 6095395874531 _ _ q926 _
                                                           (@HeckeWeil.Money.payLeft 6095395874531 _ _ _ _ (HeckeWeil.Money.payLeaf 0 6095395874531 1))))
                                                         have q1145 := fun (q906 : q88 = q89) (q907 : q85 = q87) (q908 : q79 = q86) (q909 : Real.log 1 = 0) (q910 : Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 134399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1409286143 0)) (q911 : Real.log (HeckeWeil.Money.NormLemma.qp 1409286143 0) = HeckeWeil.Money.scale 26 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) (q912 : Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q913 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q914 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q915 : q82 = q84) (q916 : q81 = q83) (q917 : q78 = q80) (q918 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                                                           (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q919 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q920 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 20 0)) ≤ HeckeWeil.Money.scale 17991 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q921 : q71 ≤ q73) (q922 : q70 < q71) (q923 : q88 < q90) => have q940 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payNeg _ _ _ _ q937) q939 (HeckeWeil.Money.flipEq _ _ q906) :); have q951 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q948 q950 (HeckeWeil.Money.flipEq _ _ q907) :);
                                                           have q957 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q954 (HeckeWeil.Money.payNeg _ _ _ _ q956) (HeckeWeil.Money.weakenEq _ _ q908) :);
                                                           have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q962 (@HeckeWeil.Money.payZero 24199192199168 _) (HeckeWeil.Money.weakenEq _ _ q909) :); have q964 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q940 q951) (HeckeWeil.Money.stepLL _ _ _ q957 q963) :); have q983 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q969 _ q967)
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q978 q982) (@HeckeWeil.Money.weakenEq _ _ q910) :); have q993 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q982
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q988 q992) (@HeckeWeil.Money.weakenEq _ _ q911) :); have q1004 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 24199168 _ _ q987 _ (@HeckeWeil.Money.payRight 24199168 _ _ q971 _ (@HeckeWeil.Money.payLeft 24199168 _ _ _ _ q973)))
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1000 q1003) (@HeckeWeil.Money.weakenEq _ _ q912) :); have q1023 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payLeft _ _ _ q999 _ q1007) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1017 q1022) (@HeckeWeil.Money.weakenEq _ _ q913) :);
                                                           have q1031 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1022 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1027 q1030) (@HeckeWeil.Money.weakenEq _ _ q914) :);
                                                           have q1032 := (HeckeWeil.Money.stepLL _ _ _ q1004 (HeckeWeil.Money.stepLL _ _ _ q1023 q1031) :); have q1033 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q983 q993) q1032 :); have q1047 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1015 _ q1037) q1046
                                                           (HeckeWeil.Money.weakenEq _ _ q915) :); have q1062 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1055 q1061 (HeckeWeil.Money.weakenEq _ _ q916) :);
                                                           have q1071 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1060 _ q1063) q1070 (HeckeWeil.Money.weakenEq _ _ q917) :);
                                                           have q1083 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1076 q1082 q918 :); have q1098 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1091 q1097 q919 :);
                                                           have q1099 := (HeckeWeil.Money.stepLT _ _ _ q1071 (HeckeWeil.Money.stepTL _ _ _ q1083 q1098) :); have q1100 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q1047 q1062) q1099 :); have q1109 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1103 q1108 q920 :); have q1113 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q1107 _ q1110) (HeckeWeil.Money.payRight _ _ _ q1107 _ q1112) q921 :); have q1123 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1121
                                                           (HeckeWeil.Money.payRight _ _ _ q1119 _ q1122) q922 :); have q1134 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1125 _ q1124) q1133 q923 :);
                                                           have q1144 := (fun (q924 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1140 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1138 q1139 q924 :);
                                                           have q1141 := (HeckeWeil.Money.stepTT _ _ _ q1123 (HeckeWeil.Money.stepTT _ _ _ q1134 q1140) :); have q1142 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q1109 q1113) q1141 :); have q1143 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q964 q1033)
                                                           (HeckeWeil.Money.stepTT _ _ _ q1100 q1142) :); (HeckeWeil.Money.crash _ q1143 :) :); (HeckeWeil.Money.refuteLt _ _ q1144 :)
                                                         have q1146 := HeckeWeil.Money.protectCut _ q905 (HeckeWeil.Money.protectCut _ q1145)
                                                         have q1151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q93 + HeckeWeil.Money.scale 2 q55) _ (@HeckeWeil.Money.payLeft 2 q94 _ q95 q77 (@HeckeWeil.Money.payLeaf 2 2 q77))
                                                         have q1152 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q77) _ (HeckeWeil.Money.payLeaf 2 2 q92)
                                                         have q1153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q93 + HeckeWeil.Money.scale 2 q55) _ q1152
                                                         let q1155 := HeckeWeil.Money.scale 4 q92
                                                         have q1156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93) _ (HeckeWeil.Money.payLeaf 0 2 q55)
                                                         have q1157 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q77 + q1155) _ q1156
                                                         have q1158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q55) _ (HeckeWeil.Money.payLeaf 0 2 q93)
                                                         have q1159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q77 + q1155) _ q1158
                                                         let q1161 := q94 + q1155
                                                         let q1162 := HeckeWeil.Money.scale 2 q93
                                                         let q1163 := q1162 + HeckeWeil.Money.scale 0 q55
                                                         have q1164 := HeckeWeil.Money.payScale 1 2 (q1161 + q1163) (HeckeWeil.Money.scale 4 q77 + q1155 + q1163) q77 (@HeckeWeil.Money.payLeft 2 _ _ _ q77
                                                           (@HeckeWeil.Money.payLeft 2 q94 _ q1155 q77 (@HeckeWeil.Money.payLeaf 2 2 q77)))
                                                         have q1169 := fun (q1147 : q93 = q93) (q1148 : q55 < q93) (q1149 : q94 ≤ q55) => have q1154 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q93
                                                           (@HeckeWeil.Money.payLeft 2 _ _ _ q93 (@HeckeWeil.Money.payLeaf 0 2 q93))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1151 q1153) (HeckeWeil.Money.weakenEq _ _ q1147) :);
                                                           have q1160 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1157 q1159 q1148 :); have q1165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1164 (@HeckeWeil.Money.payRight 1 q1163 _ q1161 q55
                                                           (@HeckeWeil.Money.payRight 1 _ _ q1162 q55 (@HeckeWeil.Money.payLeaf 0 1 q55))) q1149 :); have q1168 := (fun (q1150 : q95 ≤ q55) => have q1166 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payScale 1 2 _ _ q92 (@HeckeWeil.Money.payLeft 2 _ q1161 _ q92 (@HeckeWeil.Money.payRight 2 q95 q1155 q94 q92 (HeckeWeil.Money.payLeaf 2 2 q92))))
                                                           (@HeckeWeil.Money.payRight 1 _ _ _ q55 (@HeckeWeil.Money.payRight 1 _ _ q1162 q55 (@HeckeWeil.Money.payLeaf 1 1 q55))) q1150 :); have q1167 := (HeckeWeil.Money.stepTL _ _ _
                                                           (HeckeWeil.Money.stepLT _ _ _ q1154 q1160) (HeckeWeil.Money.stepLL _ _ _ q1165 q1166) :); (HeckeWeil.Money.crash _ q1167 :) :); (HeckeWeil.Money.refuteLe _ _ q1168 :)
                                                         let q1191 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q69
                                                         let q1192 := HeckeWeil.Money.scale 452337350348003499481863865659049483488460800 (Real.log 1) + q1191
                                                         let q1193 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q82
                                                         let q1194 := q1192 + (q1193 + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q88))
                                                         let q1195 := HeckeWeil.Money.scale 3015582335653356663212425771060329889923072000000000 q5
                                                         let q1196 := HeckeWeil.Money.scale 12184094963779161010326932179527905318640025600 1 + q1195
                                                         have q1197 := HeckeWeil.Money.payLeaf 0 30155823356533566632124257710603298899230719995569 q49
                                                         let q1198 := HeckeWeil.Money.scale 30155823356533566632124257710603298899230720000000 q65
                                                         let q1199 := q1198 + HeckeWeil.Money.scale 48736379855116644041307728718111621274560102400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1200 := HeckeWeil.Money.payRight _ _ _ q1196 _ (HeckeWeil.Money.payLeft _ _ _ q1199 _ q1197)
                                                         let q1201 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q97
                                                         let q1202 := q1201 + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q98
                                                         let q1203 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q100
                                                         let q1204 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q99
                                                         let q1205 := q1203 + q1204
                                                         let q1206 := HeckeWeil.Money.scale 30155823356533566632124257710603298899230720000000 q64 + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 1658570284609346164766834174083181439457689600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q1207 := q1202 + q1205 + q1206
                                                         have q1208 := HeckeWeil.Money.payLeft _ _ _ q1207 _ (HeckeWeil.Money.payLeft _ _ _ q1194 _ q1200)
                                                         let q1209 := q159 + q1199
                                                         let q1210 := q1196 + q1209 + q1194 + q1207
                                                         let q1211 := HeckeWeil.Money.scale 30155823356533566632124257710603298899230719995569 q49
                                                         let q1212 := q1211 + q1199
                                                         have q1213 := HeckeWeil.Money.payScale 30155823356533566632124257710603298899230719995569 1 q1210 (q1196 + q1212 + q1194 + q1207) q49 q1208
                                                         have q1214 := HeckeWeil.Money.payLeft _ _ _ q1194 _ (@HeckeWeil.Money.payLeft 3015582335653356663212425771060329889923071999556900 q1196 _ q1209 q5
                                                           (@HeckeWeil.Money.payRight 3015582335653356663212425771060329889923071999556900 q1195 _ _ q5
                                                           (@HeckeWeil.Money.payLeaf 3015582335653356663212425771060329889923072000000000 3015582335653356663212425771060329889923071999556900 q5)))
                                                         let q1215 := HeckeWeil.Money.scale 12184094963779161010326932179527905318640025600 1 + HeckeWeil.Money.scale 6031164671306713326424851542120659779846143999556900 q5
                                                         let q1216 := q1215 + q1209
                                                         have q1217 := HeckeWeil.Money.payScale 30155823356533566632124257710603298899230719995569 100 q1210 (q1216 + q1194 + q1207) q5 (HeckeWeil.Money.payLeft _ _ _ q1207 _ q1214)
                                                         have q1219 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 q82
                                                         have q1220 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 q88) _ q1219
                                                         have q1221 := HeckeWeil.Money.payRight _ _ _ q1216 _ (HeckeWeil.Money.payRight _ _ _ q1192 _ q1220)
                                                         have q1222 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1207 _ q1221)
                                                         let q1223 := HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 q82
                                                         have q1224 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 q88
                                                         have q1225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q1224
                                                         have q1226 := HeckeWeil.Money.payRight _ _ _ q1192 _ (HeckeWeil.Money.payRight _ _ _ q1223 _ q1225)
                                                         have q1227 := HeckeWeil.Money.payLeft _ _ _ q1207 _ (HeckeWeil.Money.payRight _ _ _ q1216 _ q1226)
                                                         have q1229 := HeckeWeil.Money.payLeft _ _ _ q1206 _ (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ q1202 q1205 q97
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ q1201 _ q97 (@HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 q97)))
                                                         let q1230 := HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 q88
                                                         let q1231 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1230
                                                         let q1232 := q1223 + q1231
                                                         let q1233 := q1192 + q1232
                                                         let q1234 := q1216 + q1233
                                                         have q1235 := HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 q98
                                                         have q1236 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q97) _ q1235
                                                         have q1237 := HeckeWeil.Money.payLeft _ _ _ q1206 _ (HeckeWeil.Money.payLeft _ _ _ q1205 _ q1236)
                                                         have q1238 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1234 _ q1237)
                                                         have q1240 := HeckeWeil.Money.payRight _ _ _ q1215 _ (@HeckeWeil.Money.payRight 30155823356533566632124257710603298899230720000000 _ q1199 q159 q65
                                                           (@HeckeWeil.Money.payLeft 30155823356533566632124257710603298899230720000000 q195 q1198 _ q65 (@HeckeWeil.Money.payLeaf 0 30155823356533566632124257710603298899230720000000 q65)))
                                                         let q1241 := HeckeWeil.Money.scale 0 q97 + q192
                                                         let q1242 := q1241 + q1205 + q1206
                                                         have q1243 := HeckeWeil.Money.payLeft _ _ _ q1242 _ (HeckeWeil.Money.payLeft _ _ _ q1233 _ q1240)
                                                         let q1244 := q159 + (q195 + HeckeWeil.Money.scale 48736379855116644041307728718111621274560102400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q1245 := q1215 + q1244 + q1233
                                                         have q1246 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 200000 (q1245 + q1242) (q1234 + q1242) q65 q1243
                                                         have q1247 := HeckeWeil.Money.payRight _ _ _ q1241 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 q1204 _ q1203 q99
                                                           (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ _ _ q99
                                                           (@HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 q99)))
                                                         have q1248 := HeckeWeil.Money.payRight _ _ _ q1245 _ (HeckeWeil.Money.payLeft _ _ _ q1206 _ q1247)
                                                         have q1250 := HeckeWeil.Money.payLeft _ _ _ q1233 _ (@HeckeWeil.Money.payLeft 3015582335653356663212425771060329889923072000000000 _ q1215 q1244 q5
                                                           (@HeckeWeil.Money.payRight 3015582335653356663212425771060329889923072000000000 _ _ _ q5
                                                           (@HeckeWeil.Money.payLeaf 3015582335653356663212425771060329889923071999556900 3015582335653356663212425771060329889923072000000000 q5)))
                                                         let q1251 := HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 q99
                                                         let q1252 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q1251
                                                         let q1253 := q1241 + (q1203 + q1252)
                                                         let q1254 := q1253 + q1206
                                                         let q1255 := HeckeWeil.Money.scale 3015582335653356663212425771060329889923071999556900 q5
                                                         let q1256 := HeckeWeil.Money.scale 12184094963779161010326932179527905318640025600 1 + q1255
                                                         let q1257 := q1256 + q1244
                                                         let q1258 := q1257 + q1233
                                                         have q1259 := HeckeWeil.Money.payScale 30155823356533566632124257710603298899230720000000 100 (q1258 + q1254) (q1245 + q1254) q5 (HeckeWeil.Money.payLeft _ _ _ q1254 _ q1250)
                                                         have q1260 := HeckeWeil.Money.payLeaf 30155823356533566632124257710603298899230720000000 30155823356533566632124257710603298899230720000000 q64
                                                         have q1261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q1260
                                                         have q1262 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 1658570284609346164766834174083181439457689600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q1261
                                                         have q1263 := HeckeWeil.Money.payRight _ _ _ q1258 _ (HeckeWeil.Money.payRight _ _ _ q1253 _ q1262)
                                                         have q1267 := HeckeWeil.Money.payRight _ _ _ q1257 _ (@HeckeWeil.Money.payLeft 452337350348003499481863865659049483488460800 _ q1192 q1232 _
                                                           (@HeckeWeil.Money.payLeft 452337350348003499481863865659049483488460800 _ _ q1191 _ (@HeckeWeil.Money.payLeaf 0 452337350348003499481863865659049483488460800 _)))
                                                         let q1268 := HeckeWeil.Money.scale 60311646713067133264248515421206597798461440000000 q64
                                                         let q1269 := q1268 + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         let q1270 := q1269 + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 1658570284609346164766834174083181439457689600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         have q1271 := HeckeWeil.Money.payLeft _ _ _ (q1253 + q1270) _ q1267
                                                         have q1273 := HeckeWeil.Money.payRight _ _ _ q1241 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1252 q1203 _
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ _ q1251 _ (@HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 _)))
                                                         let q1274 := HeckeWeil.Money.scale 0 (Real.log 1) + q1191 + q1232
                                                         let q1275 := q1257 + q1274
                                                         have q1276 := HeckeWeil.Money.payRight _ _ _ q1275 _ (HeckeWeil.Money.payLeft _ _ _ q1270 _ q1273)
                                                         let q1277 := q1241 + (q1203 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q1251))
                                                         have q1278 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))
                                                         have q1279 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 1658570284609346164766834174083181439457689600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _
                                                           (HeckeWeil.Money.payRight _ _ _ q1268 _ q1278)
                                                         have q1280 := HeckeWeil.Money.payRight _ _ _ q1275 _ (HeckeWeil.Money.payRight _ _ _ q1277 _ q1279)
                                                         let q1281 := q1277 + q1270
                                                         let q1282 := q1277 + (q1268 + HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 1658570284609346164766834174083181439457689600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         let q1283 := q1275 + q1282
                                                         have q1284 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 1 (q1275 + q1281) q1283 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) q1280
                                                         have q1285 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))
                                                         have q1286 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1658570284609346164766834174083181439457689600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1285
                                                         have q1287 := HeckeWeil.Money.payRight _ _ _ (q1268 + HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 95367431640624 0))) _ q1286
                                                         have q1288 := HeckeWeil.Money.payRight _ _ _ q1275 _ (HeckeWeil.Money.payRight _ _ _ q1277 _ q1287)
                                                         have q1290 := HeckeWeil.Money.payLeaf 48736379855116644041307728718111621274560102400 3920257036349363662176153502378428856899993600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1291 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q1290)
                                                         have q1292 := HeckeWeil.Money.payLeft _ _ _ q1274 _ (HeckeWeil.Money.payRight _ _ _ q1256 _ q1291)
                                                         let q1293 := q1256 + (q159 + (q195 + HeckeWeil.Money.scale 52656636891466007703483882220490050131460096000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                         have q1294 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 26 q1283 (q1293 + q1274 + q1282) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q1282 _ q1292)
                                                         have q1295 := HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 (Real.log 1)
                                                         have q1296 := HeckeWeil.Money.payLeft _ _ _ q1232 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1295)
                                                         have q1297 := HeckeWeil.Money.payLeft _ _ _ q1282 _ (HeckeWeil.Money.payRight _ _ _ q1293 _ q1296)
                                                         have q1299 := HeckeWeil.Money.payLeaf 1658570284609346164766834174083181439457689600 1507791167826678331606212885530164944961536000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q1300 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1299
                                                         have q1301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q1300
                                                         have q1302 := HeckeWeil.Money.payRight _ _ _ q1277 _ (HeckeWeil.Money.payRight _ _ _ q1269 _ q1301)
                                                         let q1303 := q1293 + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log 1) + q1191 + q1232)
                                                         let q1304 := q1277 + (q1269 + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 3166361452436024496373047059613346384419225600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                                                         have q1305 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 10 (q1303 + q1281) (q1303 + q1304) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                           (HeckeWeil.Money.payRight _ _ _ q1303 _ q1302)
                                                         have q1306 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 (Real.log 1)
                                                         have q1307 := HeckeWeil.Money.payLeft _ _ _ q1232 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1306)
                                                         have q1308 := HeckeWeil.Money.payLeft _ _ _ q1304 _ (HeckeWeil.Money.payRight _ _ _ q1293 _ q1307)
                                                         let q1310 := HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 (Real.log 1) + q1191
                                                         have q1311 := HeckeWeil.Money.payRight _ _ _ q1310 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1231 q1223 _
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ _ q1230 _ (@HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 _)))
                                                         have q1312 := HeckeWeil.Money.payLeft _ _ _ q1304 _ (HeckeWeil.Money.payRight _ _ _ q1293 _ q1311)
                                                         have q1313 := HeckeWeil.Money.payLeaf 3166361452436024496373047059613346384419225600 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q1314 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1313
                                                         have q1315 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q1314
                                                         have q1316 := HeckeWeil.Money.payRight _ _ _ q1277 _ (HeckeWeil.Money.payRight _ _ _ q1269 _ q1315)
                                                         let q1317 := q1223 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q1230)
                                                         let q1318 := q1310 + q1317
                                                         let q1319 := q1293 + q1318
                                                         let q1320 := q1269 + (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) + (HeckeWeil.Money.scale 3317140569218692329533668348166362878915379200 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                         let q1321 := q1277 + q1320
                                                         let q1322 := q1319 + q1321
                                                         have q1323 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 1 (q1319 + q1304) q1322 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                           (HeckeWeil.Money.payRight _ _ _ q1319 _ q1316)
                                                         have q1324 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                         have q1325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3317140569218692329533668348166362878915379200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1324
                                                         have q1326 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q1325
                                                         have q1327 := HeckeWeil.Money.payRight _ _ _ q1277 _ (HeckeWeil.Money.payRight _ _ _ q1269 _ q1326)
                                                         have q1328 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1323 (HeckeWeil.Money.payRight _ _ _ q1319 _ q1327)
                                                         have q1332 := HeckeWeil.Money.payLeaf 52656636891466007703483882220490050131460096000 301558233565335666321242577106032988992307200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1333 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q1332)
                                                         have q1334 := HeckeWeil.Money.payLeft _ _ _ q1318 _ (HeckeWeil.Money.payRight _ _ _ q1256 _ q1333)
                                                         let q1335 := q159 + (q195 + HeckeWeil.Money.scale 52958195125031343369805124797596083120452403200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         let q1336 := q1256 + q1335
                                                         have q1337 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 2 q1322 (q1336 + q1318 + q1321) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q1321 _ q1334)
                                                         have q1338 := HeckeWeil.Money.payLeaf 301558233565335666321242577106032988992307200 150779116782667833160621288553016494496153600 (Real.log 1)
                                                         have q1339 := HeckeWeil.Money.payLeft _ _ _ q1317 _ (HeckeWeil.Money.payLeft _ _ _ q1191 _ q1338)
                                                         have q1340 := HeckeWeil.Money.payLeft _ _ _ q1321 _ (HeckeWeil.Money.payRight _ _ _ q1336 _ q1339)
                                                         have q1342 := HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 q100
                                                         have q1343 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0)) + q1251) _ q1342
                                                         have q1344 := HeckeWeil.Money.payLeft _ _ _ q1320 _ (HeckeWeil.Money.payRight _ _ _ q1241 _ q1343)
                                                         let q1345 := q1336 + (q1192 + q1317)
                                                         have q1346 := HeckeWeil.Money.payRight _ _ _ q1241 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1252 q324 _
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ _ q1251 _ (@HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 _)))
                                                         have q1347 := HeckeWeil.Money.payRight _ _ _ q1345 _ (HeckeWeil.Money.payLeft _ _ _ q1320 _ q1346)
                                                         have q1348 := HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 q97
                                                         have q1349 := HeckeWeil.Money.payLeft _ _ _ (q324 + q1252) _ (HeckeWeil.Money.payLeft _ _ _ q192 _ q1348)
                                                         have q1350 := HeckeWeil.Money.payRight _ _ _ q1345 _ (HeckeWeil.Money.payLeft _ _ _ q1320 _ q1349)
                                                         let q1352 := q1201 + q192
                                                         let q1353 := q1352 + (q324 + q1252)
                                                         let q1354 := q1353 + q1320
                                                         have q1355 := HeckeWeil.Money.payLeft _ _ _ q1354 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ _ q1336 q82
                                                           (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1317 q1192 q82
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 q1193 q1223 _ q82 q1219)))
                                                         have q1356 := HeckeWeil.Money.payRight _ _ _ q1192 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1231 q1193 _
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ _ q1230 _ (@HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 _)))
                                                         have q1357 := HeckeWeil.Money.payLeft _ _ _ q1354 _ (HeckeWeil.Money.payRight _ _ _ q1336 _ q1356)
                                                         let q1358 := q1193 + q1231
                                                         have q1359 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 q69
                                                         have q1360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 452337350348003499481863865659049483488460800 (Real.log 1)) _ q1359
                                                         have q1361 := HeckeWeil.Money.payRight _ _ _ q1336 _ (HeckeWeil.Money.payLeft _ _ _ q1358 _ q1360)
                                                         have q1362 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1357 (HeckeWeil.Money.payLeft _ _ _ q1354 _ q1361)
                                                         let q1364 := HeckeWeil.Money.scale 452337350348003499481863865659049483488460800 (Real.log 1) + HeckeWeil.Money.scale 301558233565335666321242577106032988992307200 q69 + q1358
                                                         have q1365 := HeckeWeil.Money.payLeft _ _ _ q1364 _ (@HeckeWeil.Money.payLeft 12033315846996493177166310890974888824143872000 _ q1256 q1335 _
                                                           (@HeckeWeil.Money.payLeft 12033315846996493177166310890974888824143872000 _ _ q1255 _
                                                           (@HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 12033315846996493177166310890974888824143872000 _)))
                                                         let q1366 := HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 1 + q1255
                                                         let q1367 := q1366 + q1335 + q1364 + q1354
                                                         have q1368 := HeckeWeil.Money.payScale 1736158685182007383806999118593981939712000 6931 q1367 (q1336 + q1364 + q1354) 1 (HeckeWeil.Money.payLeft _ _ _ q1354 _ q1365)
                                                         have q1369 := HeckeWeil.Money.payLeaf 52958195125031343369805124797596083120452403200 17361586851820073838069991185939819397120000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1370 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q1369)
                                                         have q1371 := HeckeWeil.Money.payLeft _ _ _ q1364 _ (HeckeWeil.Money.payRight _ _ _ q1366 _ q1370)
                                                         let q1372 := q1366 + (q159 + (q195 + HeckeWeil.Money.scale 70319781976851417207875115983535902517572403200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q1364
                                                         let q1373 := q1372 + q1354
                                                         have q1374 := HeckeWeil.Money.payScale 1736158685182007383806999118593981939712000 10000 q1367 q1373 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q1354 _ q1371)
                                                         have q1376 := HeckeWeil.Money.payLeaf 1658570284609346164766834174083181439457689600 1658570284609346164766834174083181439457689600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                         have q1377 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1376
                                                         have q1378 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0))) _ q1377
                                                         have q1379 := HeckeWeil.Money.payRight _ _ _ q1353 _ (HeckeWeil.Money.payRight _ _ _ q1269 _ q1378)
                                                         let q1380 := q1353 + q1270
                                                         let q1381 := q1372 + q1380
                                                         have q1382 := HeckeWeil.Money.payScale 404924385890953653507527874532026718617600 4096 q1381 q1373 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                           (HeckeWeil.Money.payRight _ _ _ q1372 _ q1379)
                                                         have q1383 := HeckeWeil.Money.payLeaf 70319781976851417207875115983535902517572403200 7702471668417720397020195229348212241543987200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1384 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q1383)
                                                         have q1385 := HeckeWeil.Money.payLeft _ _ _ q1364 _ (HeckeWeil.Money.payRight _ _ _ q1366 _ q1384)
                                                         let q1386 := q1366 + (q159 + (q195 + HeckeWeil.Money.scale 78022253645269137604895311212884114759116390400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q1364
                                                         have q1387 := HeckeWeil.Money.payScale 404924385890953653507527874532026718617600 19022 q1381 (q1386 + q1380) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q1380 _ q1385)
                                                         have q1391 := HeckeWeil.Money.payLeaf 0 30155823356533566632124257710603298899230720000000 q65
                                                         have q1392 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 78022253645269137604895311212884114759116390400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1391
                                                         have q1393 := HeckeWeil.Money.payRight _ _ _ q1366 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q1392)
                                                         have q1394 := HeckeWeil.Money.payLeft _ _ _ (q1353 + q1206) _ (HeckeWeil.Money.payLeft _ _ _ q1364 _ q1393)
                                                         have q1396 := HeckeWeil.Money.payLeaf 150779116782667833160621288553016494496153600 150779116782667833160621288553016494496153600 q99
                                                         have q1397 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 150779116782667833160621288553016494496153600 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0))) _ q1396
                                                         have q1398 := HeckeWeil.Money.payRight _ _ _ q1352 _ (HeckeWeil.Money.payRight _ _ _ q324 _ q1397)
                                                         let q1399 := q1198 + HeckeWeil.Money.scale 78022253645269137604895311212884114759116390400 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         let q1400 := q1366 + (q159 + q1399) + q1364
                                                         have q1401 := HeckeWeil.Money.payRight _ _ _ q1400 _ (HeckeWeil.Money.payLeft _ _ _ q1206 _ q1398)
                                                         have q1402 := HeckeWeil.Money.payLeft _ _ _ (q324 + q1204) _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 q192 _ q1201 q98 q1235)
                                                         have q1403 := HeckeWeil.Money.payRight _ _ _ q1400 _ (HeckeWeil.Money.payLeft _ _ _ q1206 _ q1402)
                                                         let q1405 := q1202 + (q324 + q1204) + q1206
                                                         have q1406 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (@HeckeWeil.Money.payLeft 30155823356533566632124257710603298899230719995569 _ _ q1364 q49
                                                           (@HeckeWeil.Money.payRight 30155823356533566632124257710603298899230719995569 _ _ q1366 q49
                                                           (@HeckeWeil.Money.payLeft 30155823356533566632124257710603298899230719995569 q159 q1211 q1399 q49 q1197)))
                                                         let q1409 := q1211 + (q1198 + HeckeWeil.Money.scale 97321980593450620249454836147670226054624051200 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                         have q1410 := HeckeWeil.Money.payLeaf 0 150779116782667833160621288553016494496153600 1
                                                         have q1411 := HeckeWeil.Money.payLeft _ _ _ q1409 _ (HeckeWeil.Money.payLeft _ _ _ q1255 _ q1410)
                                                         have q1412 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payLeft _ _ _ q1364 _ q1411)
                                                         have q1413 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ _ q1405 q69
                                                           (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1364 _ q69 (HeckeWeil.Money.payLeft _ _ _ q1358 _ q1360))) q1412
                                                         have q1414 := HeckeWeil.Money.payRight _ _ _ q1366 _ (@HeckeWeil.Money.payRight 19299726948181482644559524934786111295507660800 q1399 _ q1211 _
                                                           (@HeckeWeil.Money.payRight 19299726948181482644559524934786111295507660800 _ _ q1198 _
                                                           (@HeckeWeil.Money.payLeaf 78022253645269137604895311212884114759116390400 19299726948181482644559524934786111295507660800 _)))
                                                         have q1415 := HeckeWeil.Money.payLeft _ _ _ q1405 _ (HeckeWeil.Money.payLeft _ _ _ q1364 _ q1414)
                                                         let q1416 := q1366 + (q1211 + q1399) + q1364 + q1405
                                                         have q1417 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 128 q1416 (q1366 + q1409 + q1364 + q1405) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1415
                                                         have q1418 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1413 (HeckeWeil.Money.payNeg _ _ _ _ q1417)
                                                         let q1419 := HeckeWeil.Money.scale 0 1 + q1255 + q1409
                                                         let q1420 := q1192 + q1358
                                                         have q1421 := HeckeWeil.Money.payScale 443100 340282366920938463463374607431768211456 (q1419 + q1420 + q1405) q1416 q102 q1418
                                                         have q1422 := HeckeWeil.Money.payLeaf 3015582335653356663212425771060329889923071999556900 443100 q5
                                                         have q1423 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1422
                                                         have q1424 := HeckeWeil.Money.payLeft _ _ _ q1420 _ (HeckeWeil.Money.payLeft _ _ _ q1409 _ q1423)
                                                         let q1426 := HeckeWeil.Money.scale 0 1 + q1195
                                                         let q1427 := q1426 + q1409
                                                         have q1428 := HeckeWeil.Money.payRight _ _ _ q1427 _ (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1358 q1192 q88
                                                           (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1231 q1193 q88 q1225))
                                                         have q1429 := HeckeWeil.Money.payLeaf 97321980593450620249454836147670226054624051200 150779116782667833160621288553016494496153600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                         have q1430 := HeckeWeil.Money.payRight _ _ _ q1211 _ (HeckeWeil.Money.payRight _ _ _ q1198 _ q1429)
                                                         have q1431 := HeckeWeil.Money.payLeft _ _ _ q1194 _ (HeckeWeil.Money.payRight _ _ _ q1426 _ q1430)
                                                         let q1432 := q1426 + (q1211 + (q1198 + HeckeWeil.Money.scale 97472759710233288082615457436223242549120204800 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q1194
                                                         have q1433 := HeckeWeil.Money.payScale 150779116782667833160621288553016494496153600 1 (q1427 + q1194 + q1405) (q1432 + q1405) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                           (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1431)
                                                         have q1434 := HeckeWeil.Money.payRight _ _ _ q1432 _ (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 _ _ q1206 q100
                                                           (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 _ q1205 q1202 q100
                                                           (@HeckeWeil.Money.payLeft 150779116782667833160621288553016494496153600 q324 q1203 q1204 q100 q1342)))
                                                         have q1436 := HeckeWeil.Money.payRight _ _ _ q1426 _ (@HeckeWeil.Money.payRight 48736379855116644041307728718111621274560102400 q1199 _ q1211 _
                                                           (@HeckeWeil.Money.payRight 48736379855116644041307728718111621274560102400 _ _ q1198 _
                                                           (@HeckeWeil.Money.payLeaf 48736379855116644041307728718111621274560102400 48736379855116644041307728718111621274560102400 _)))
                                                         have q1437 := HeckeWeil.Money.payLeft _ _ _ q1207 _ (HeckeWeil.Money.payLeft _ _ _ q1194 _ q1436)
                                                         have q1438 := HeckeWeil.Money.payScale 12184094963779161010326932179527905318640025600 4 (q1426 + q1212 + q1194 + q1207) (q1432 + q1207) (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) q1437
                                                         have q1439 := HeckeWeil.Money.payLeaf 0 12184094963779161010326932179527905318640025600 1
                                                         have q1440 := HeckeWeil.Money.payLeft _ _ _ q1212 _ (HeckeWeil.Money.payLeft _ _ _ q1195 _ q1439)
                                                         have q1441 := HeckeWeil.Money.payLeft _ _ _ q1207 _ (HeckeWeil.Money.payLeft _ _ _ q1194 _ q1440)
                                                         have q1447 := fun (q1170 : q61 = q62) (q1171 : q88 = q89) (q1172 : q97 = -q98) (q1173 : q99 = HeckeWeil.Money.scale 200000 q65) (q1174 : q64 = q62) (q1175 : Real.log 1 = 0)
                                                           (q1176 : Real.log (HeckeWeil.Money.NormLemma.qp 6399999999999999999999 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0)) + Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 67108863 0)) (q1177 : Real.log (HeckeWeil.Money.NormLemma.qp 67108863 0) = HeckeWeil.Money.scale 26 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1178 : Real.log (HeckeWeil.Money.NormLemma.qp 95367431640624 0) = HeckeWeil.Money.scale 10 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log 1) (q1179 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q1180 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q1181 : q100 = q101) (q1182 : q82 = q84) (q1183 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q1184 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
                                                           (HeckeWeil.Money.NormLemma.qp 1 0))) (q1185 : q64 ≤ q65) (q1186 : q99 ≤ q98) (q1187 : 0 < q49) (q1188 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q102 ≤ q5)
                                                           (q1189 : q88 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q100) => have q1218 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1213 q1217
                                                           (HeckeWeil.Money.weakenEq _ _ q1170) :); have q1228 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1222 q1227 (HeckeWeil.Money.flipEq _ _ q1171) :);
                                                           have q1239 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1234 _ q1229) q1238 (HeckeWeil.Money.weakenEq _ _ q1172) :);
                                                           have q1249 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1246 q1248 (HeckeWeil.Money.flipEq _ _ q1173) :); have q1264 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1259 q1263
                                                           (HeckeWeil.Money.flipEq _ _ q1174) :); have q1265 := (HeckeWeil.Money.stepLL _ _ _ q1239 (HeckeWeil.Money.stepLL _ _ _ q1249 q1264) :); have q1266 := (HeckeWeil.Money.stepLL _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q1218 q1228) q1265 :); have q1272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1271
                                                           (@HeckeWeil.Money.payZero 452337350348003499481863865659049483488460800 _) (HeckeWeil.Money.weakenEq _ _ q1175) :); have q1289 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1276
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1284 q1288) (@HeckeWeil.Money.weakenEq _ _ q1176) :); have q1298 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1288
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1294 q1297) (@HeckeWeil.Money.weakenEq _ _ q1177) :); have q1309 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 150779116782667833160621288553016494496153600 q1281 q1282 _ _ (HeckeWeil.Money.payRight _ _ _ q1277 _ q1279))
                                                           (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1305 q1308) (@HeckeWeil.Money.weakenEq _ _ q1178) :); have q1329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1312 q1328
                                                           (@HeckeWeil.Money.weakenEq _ _ q1179) :); have q1330 := (HeckeWeil.Money.stepLL _ _ _ q1298 (HeckeWeil.Money.stepLL _ _ _ q1309 q1329) :);
                                                           have q1331 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1272 q1289) q1330 :); have q1341 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (HeckeWeil.Money.payRight _ _ _ q1319 _ q1327) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1337 q1340) (@HeckeWeil.Money.weakenEq _ _ q1180) :);
                                                           have q1351 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1345 _ q1344) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1347 q1350)
                                                           (HeckeWeil.Money.weakenEq _ _ q1181) :); have q1363 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1355 q1362 (HeckeWeil.Money.weakenEq _ _ q1182) :);
                                                           have q1375 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1368 q1374 q1183 :); have q1388 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1382 q1387 q1184 :);
                                                           have q1389 := (HeckeWeil.Money.stepLT _ _ _ q1363 (HeckeWeil.Money.stepTL _ _ _ q1375 q1388) :); have q1390 := (HeckeWeil.Money.stepLT _ _ _
                                                           (HeckeWeil.Money.stepLL _ _ _ q1341 q1351) q1389 :); have q1395 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payRight 30155823356533566632124257710603298899230720000000 _ q1380 q1386 q64
                                                           (@HeckeWeil.Money.payRight 30155823356533566632124257710603298899230720000000 q1206 q1270 q1353 q64 q1262)) q1394 q1185 :);
                                                           have q1404 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1401 q1403 q1186 :); have q1407 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                           (@HeckeWeil.Money.payZero 30155823356533566632124257710603298899230719995569 _) q1406 q1187 :); have q1408 := (HeckeWeil.Money.stepLT _ _ _ q1395
                                                           (HeckeWeil.Money.stepLT _ _ _ q1404 q1407) :); have q1425 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1421 (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1424) q1188 :);
                                                           have q1435 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1405 _ q1428) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1433 q1434) q1189 :); have q1446 := (fun
                                                           (q1190 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1442 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1438 q1441 q1190 :);
                                                           have q1443 := (HeckeWeil.Money.stepLT _ _ _ q1425 (HeckeWeil.Money.stepTT _ _ _ q1435 q1442) :); have q1444 := (HeckeWeil.Money.stepTT _ _ _ q1390
                                                           (HeckeWeil.Money.stepTT _ _ _ q1408 q1443) :); have q1445 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1266 q1331) q1444 :); (HeckeWeil.Money.crash _ q1445 :) :);
                                                           (HeckeWeil.Money.refuteLt _ _ q1446 :)
                                                         have q1448 := HeckeWeil.Money.DB.scaleSame 6399999999999999999999 0 ((Nat.cast N)⁻¹)
                                                         have q1449 := HeckeWeil.Money.stepTL _ _ _ q41 (HeckeWeil.Money.flipEq _ _ q44)
                                                         have q1450 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100)
                                                           (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                           (@HeckeWeil.Money.NormLemma.rpnat q4 99))
                                                         have q1451 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1450 (HeckeWeil.Money.NormLemma.rr (P u))
                                                         have q1452 := HeckeWeil.Money.Translate.yes _ _ q1451 (@And.left _ _ (@P_bounds u))
                                                         have q1453 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q1449) q1452
                                                         have q1454 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                         have q1455 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
                                                         have q1456 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 A) (HeckeWeil.Money.NormLemma.tr _ _ _ q1454 q1455)
                                                         have q1457 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (P u)) q1456
                                                         have q1458 := HeckeWeil.Money.NormLemma.tr _ _ _ q1457 (HeckeWeil.Money.NormLemma.rpnat (P u) 199999)
                                                         have q1459 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (P u) (100 * A)) q1458
                                                         have q1460 := HeckeWeil.Money.Translate.r_le _ _ _ _ q1459 (HeckeWeil.Money.NormLemma.rr (Nat.cast N))
                                                         have q1461 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q1453) (HeckeWeil.Money.Translate.yes _ _ q1460 fine)
                                                         have q1462 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (Nat.cast N)) q1461
                                                         have q1463 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.Same.pos q1448 q1462)
                                                         have q1464 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q1453) (HeckeWeil.Money.Translate.yes _ _ q1460 fine)
                                                         have q1465 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q1449) q1452
                                                         have q1466 := HeckeWeil.Money.DB.logPosLe _ _ q1449 (HeckeWeil.Money.weakenEq _ _ q44)
                                                         have q1467 := HeckeWeil.Money.LogConst.powBound 20 1 4096 17991 rfl
                                                         have q1468 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                         have q1469 := HeckeWeil.Money.LogConst.splitLog 95367431640624 24 10 0 rfl
                                                         have q1470 := HeckeWeil.Money.LogConst.splitLog 1409286143 1 26 20 rfl
                                                         have q1471 := HeckeWeil.Money.LogConst.splitLog 134399999999999999999999 95367431640624 1 1409286143 rfl
                                                         have q1472 := HeckeWeil.Money.LogConst.splitLog 67108863 1 26 0 rfl
                                                         have q1473 := HeckeWeil.Money.LogConst.splitLog 6399999999999999999999 95367431640624 1 67108863 rfl
                                                         have q1474 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) ((10 ^ 6 : ℝ) :)
                                                         have q1475 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                                         have q1476 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                                         have q1477 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                                         have q1478 := HeckeWeil.Money.NormLemma.tr _ _ _ q1475 (HeckeWeil.Money.NormLemma.tr _ _ _ q1476 q1477)
                                                         have q1479 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q1478
                                                         have q1480 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1479) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                                         have q1481 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q1480
                                                         have q1482 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
                                                         have q1483 := HeckeWeil.Money.NormLemma.tr _ _ _ q1474 (HeckeWeil.Money.NormLemma.tr _ _ _ q1481 q1482)
                                                         have q1484 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q1483
                                                         have q1485 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                                           (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) q1484
                                                         have q1486 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q65) q1485
                                                         have q1487 := HeckeWeil.Money.Translate.yes _ _ q1486 (@And.right _ _ (@P_bounds u))
                                                         have q1488 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
                                                         have q1489 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
                                                         have q1490 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
                                                         have q1491 := HeckeWeil.Money.NormLemma.tr _ _ _ q1488 (HeckeWeil.Money.NormLemma.tr _ _ _ q1489 q1490)
                                                         have q1492 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q1491
                                                         have q1493 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q1492
                                                         have q1494 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
                                                         have q1495 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q1493 q1494)
                                                         have q1496 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 63) q1495
                                                         have q1497 := HeckeWeil.Money.NormLemma.qp_mul 63 0 99999999999999999999 0 6399999999999999999999 0 rfl
                                                         have q1498 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                                           (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _)) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                         have q1499 := HeckeWeil.Money.NormLemma.tr _ _ _ q1498 (HeckeWeil.Money.NormLemma.rpnat q49 1)
                                                         have q1500 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q5 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN
                                                           (L u) 2) q1499
                                                         have q1501 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 20) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1500)
                                                         have q1502 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 21 (L u ^ 2 :)) q1501
                                                         have q1503 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1496 q1497) q1502
                                                         have q1504 := HeckeWeil.Money.NormLemma.tr _ _ _ q1503 (@HeckeWeil.Money.NormLemma.tr _ _ q77 (@HeckeWeil.Money.NormLemma.tiass' _ _ q76) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q76 q76
                                                           (@HeckeWeil.Money.NormLemma.qp_mul 6399999999999999999999 0 20 0 134399999999999999999999 0 rfl) (@HeckeWeil.Money.NormLemma.rr q76)))
                                                         have q1505 := HeckeWeil.Money.NormLemma.tr _ (64 * OfScientific.ofScientific 1 false 20 * (Nat.cast N)⁻¹) _ (HeckeWeil.Money.Translate.rdiv r0 (Nat.cast N))
                                                           (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1496 q1497) (@HeckeWeil.Money.NormLemma.rr _))
                                                         have q1506 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1504 q1505
                                                         have q1507 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q49 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
                                                           (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _))
                                                         have q1508 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q1507
                                                         have q1509 := HeckeWeil.Money.NormLemma.tr _ _ _ q1508 (HeckeWeil.Money.NormLemma.ti1' q55)
                                                         have q1510 := HeckeWeil.Money.NormLemma.tr _ (1 * (q5 * 100)⁻¹) _ (HeckeWeil.Money.Translate.rdiv 1 (L u)) q1509
                                                         have q1511 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q1506 q1510
                                                         have q1513 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                         have q1516 := fun (q1 : ¬q3 ≤ 1 / L u) => have q1512 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1511 q1) :); have q1514 := (HeckeWeil.Money.protectCut _ q506
                                                           (HeckeWeil.Money.protectCut _ q530) (HeckeWeil.Money.protectCut _ q560) (HeckeWeil.Money.protectCut _ q583) q1146 (HeckeWeil.Money.protectCut _ q1169)
                                                           (HeckeWeil.Money.protectCut _ q1447) q46 q1463 q1464 q1465 q1466 (HeckeWeil.Money.DB.rpLog _ _ _ q39 q40) (@HeckeWeil.Money.DB.logPosLe _ q21 (@Real.exp_pos _) q23) q1467 q1468
                                                           (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                                                           (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) q1469 q1470 q1471 q1472 q1473 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q1487 q1512
                                                           (@Real.log_exp _) q1513 (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.powLog (P u) 200000) (HeckeWeil.Money.NormLemma.rr q93) (Real.log_inv (Nat.cast N)) (Real.log_inv q75)
                                                           (HeckeWeil.Money.DB.powLog q49 2) (Real.log_inv q49) (HeckeWeil.Money.DB.mulScale 99 0 q5) HeckeWeil.Money.DB.onePos :); have q1515 := (HeckeWeil.Money.protectCut _ q53
                                                           (HeckeWeil.Money.protectCut _ q59 q1514) :); (HeckeWeil.Money.badPair _ _ q47 q1515 :)
                                                         exact Classical.byContradiction q1516)
  unfold label
  generalize W.probe = p at h ⊢
  dsimp only
  (suffices q0 : ∀ (capture : ℕ), Nat.cast ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture⌉₊ ≤ OfNat.ofNat (nat_lit 21) / L u ^ OfNat.ofNat (nat_lit 2) * Nat.cast (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat
     (nat_lit 2)))) → ∀ (capture_1 : Type) (p : Port capture_1 (Fin (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat (nat_lit 2)))))) {x y : capture_1}, (p.get x).val ≤ (p.get y).val + ⌈Nat.cast
     (nat_lit 20) * s * Nat.cast capture⌉₊ → tilt N ((bucketStd N (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat (nat_lit 2)))) ∘ p.get) y) ≤ tilt N ((bucketStd N (upDy (Nat.cast capture * (s * L u ^ OfNat.ofNat
     (nat_lit 2)))) ∘ p.get) x) + OfNat.ofNat (nat_lit 1) / L u from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q5 := band q4 s
      let q6 := fixed ℝ
      let q7 := 20 * std s
      let q8 : (Hy ℝ) := hnatCast q4
      let q9 := q7 * q8
      have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 19)
      let q22 := std (21 / L u ^ 2)
      let q23 := k u q4 s
      let q24 : (Hy ℝ) := hnatCast q23
      let q37 := D.S
      let q41 := ProbeV u q4 s
      let q47 := HP q37 q41
      let q66 := HFin q23
      let q70 := hval (ieval (hpGet p) y)
      let q88 := bucket N q23
      have q89 := @icomp._proof_1 q37 q66 (fixed (Fin N)) q88 (hpGet p)
      have q119 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) (@Transfer.tr_std q1 ℝ s)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => Nat.cast 20 * s)
        (@Transfer.Prog.models_empty q1) q10 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q22 _ ((fun i => 21 / L u ^ 2 : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _) :);
        have q117 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (q2 i)) q11 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q7 q8) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i => Nat.cast 20 * s * Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q15 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q9) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => ⌈Nat.cast 20 * s * Nat.cast (q2 i)⌉₊)
        (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast q5) _ (fun i =>
        Nat.cast ⌈Nat.cast 20 * s * Nat.cast (q2 i)⌉₊) (@Transfer.Prog.models_empty q1) q19 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ q12 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q23 _ (fun i => upDy (Nat.cast (q2 i) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q23) _ q26 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q24 _ ((fun i => Nat.cast (upDy (Nat.cast (q2 i) * (s * L u ^ 2))) : (ShelfModel.Sample → ℝ)) :) q28 q27 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q22 q24) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q22 * q24) _ (fun i => 21 / L u ^ 2 * Nat.cast (upDy (Nat.cast (q2 i) * (s * L u ^ 2))) :) q20 q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q116 := (fun (q33 : Reidx q1) (q34 : (∀ (i : ShelfModel.Sample), Nat.cast ⌈Nat.cast 20 * s * Nat.cast (q2 (q33.run i))⌉₊ ≤ 21 / L u ^ 2 * Nat.cast
        (upDy (Nat.cast (q2 (q33.run i)) * (s * L u ^ 2))) :)) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => upDy (Nat.cast (q2 (q33.run i)) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q33.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx q1 _ _ _ q2 q3 q33))) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q39 :); have q114 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q33.stage q37 q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q37 _ q35 (@Transfer.Prog.models_empty q33.stage) q36 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q41 _ (fun i => Fin (upDy (Nat.cast (q2
        (q33.run i)) * (s * L u ^ 2))) :) q38 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q42 :); have q113 := (fun (q44 : Reidx q33.stage) (q45 : ((i : ShelfModel.Sample) → Port (q35 (q44.run i)) (Fin
        (upDy (Nat.cast (q2 (q33.run (q44.run i))) * (s * L u ^ 2)))) :)) (q46 : Rep q44.stage p q45) => have q111 := (fun (q48 : Reidx q44.stage) (q49 : (i : ShelfModel.Sample) → q35 (q44.run (q48.run i))) (q50 : Rep q48.stage x q49) =>
        have q109 := (fun (q51 : Reidx q48.stage) (q52 : (i : ShelfModel.Sample) → q35 (q44.run (q48.run (q51.run i)))) (q53 : Rep q51.stage y q52) => have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q33) q44) q48) q51 :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q33.run (q44.run (q48.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i))))) * (s * L u ^ 2)) :)
        (@Transfer.Prog.models_empty q51.stage) q56 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q44) q48) q51 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => q35 (q44.run
        (q48.run (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q41 _ (fun i => Fin (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run
        (q51.run i))))) * (s * L u ^ 2))) :) q59 (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q47 _ p _ (fun i => q45 (q48.run (q51.run i))) q60 (Rep.reidx
        (@Rep.reidx _ q47 _ p q45 q46 q48) q51) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q37 q41 p) _ q61 :); have q63 := (@Transfer.Prog.models_push q51.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q37 q41) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) q41) (hpGet p)
        ((fun i => ⟨⟨PUnit.unit, q35 (q44.run (q48.run (q51.run i)))⟩, Fin (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i))))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q45
        (q48.run (q51.run i))).get) q60 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ x _ (fun i => q49 (q51.run i)) q63 (Rep.reidx q50 q51) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q37 q41 (hpGet p) x) _ q64 :); have q67 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q66 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q23) (ieval
        (hpGet p) x) ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i))))) * (s * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q45 (q48.run (q51.run i))).get (q49
        (q51.run i))) q57 q65 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q23 (ieval (hpGet p) x)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval (hpGet p) x)) _ (fun i =>
        ((q45 (q48.run (q51.run i))).get (q49 (q51.run i))).val) (@Transfer.Prog.models_empty q51.stage) q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ y _ q52 q63 q53 :);
        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q37 q41 (hpGet p) y) _ q71 :); have q73 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q66 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q23) (ieval (hpGet p) y) ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i))))) * (s * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q45 (q48.run
        (q51.run i))).get (q52 i)) q57 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q23 (ieval (hpGet p) y)) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q70 _ (fun i => ((q45 (q48.run
        (q51.run i))).get (q52 i)).val) (@Transfer.Prog.models_empty q51.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ s)) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i =>
        Nat.cast 20 * s) (@Transfer.Prog.models_empty q51.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i)))))) q77
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q55) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q7 q8) _ q78 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q6 _ q9 _ (fun i => Nat.cast 20 * s * Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i)))))) (@Transfer.Prog.models_empty q51.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q9) _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => ⌈Nat.cast 20 * s * Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run i)))))⌉₊) q75 q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q70 q5) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q70 + q5) _ (fun i => ((q45 (q48.run (q51.run i))).get (q52 i)).val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q33.run
        (q44.run (q48.run (q51.run i)))))⌉₊) q69 q83 :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q84 :); have q108 := (fun (q86 : Reidx q51.stage) (q87 : ∀ (i : ShelfModel.Sample), ((q45 (q48.run (q51.run
        (q86.run i)))).get (q49 (q51.run (q86.run i)))).val ≤ ((q45 (q48.run (q51.run (q86.run i)))).get (q52 (q86.run i))).val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run (q86.run i))))))⌉₊) =>
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run (q86.run i)))))) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q86.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ _ _ _ _ q54 q86))) :);
        have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => q35 (q44.run (q48.run (q51.run (q86.run i)))))
        (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q58 q86) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q66 _ (fun i => Fin (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run
        (q86.run i)))))) * (s * L u ^ 2))) :) q92 q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q93 (@Transfer.tr_std q86.stage Type (Fin N)) :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qi1 q23) _ q90 :); have q96 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q66 (fixed
        (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) q66) (fixed (Fin N))) q88 ((fun i => ⟨⟨⟨PUnit.unit, q35 (q44.run (q48.run (q51.run (q86.run i))))⟩, Fin (upDy (Nat.cast (q2 (q33.run
        (q44.run (q48.run (q51.run (q86.run i)))))) * (s * L u ^ 2)))⟩, Fin N⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i => bucketStd N (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run
        (q86.run i)))))) * (s * L u ^ 2))) :) q94 q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q37 q66 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q93 (@Rep.reidx _ q47 _ p _ (Rep.reidx
        (@Rep.reidx _ q47 _ p q45 q46 q48) q51) q86)) :); have q98 := (@Transfer.Prog.models_push q86.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q37 q66)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q66 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) q66) (fixed (Fin N))) q88) (hpGet p) ((fun i =>
        ⟨⟨⟨⟨PUnit.unit, q35 (q44.run (q48.run (q51.run (q86.run i))))⟩, Fin (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run (q86.run i)))))) * (s * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run
        (q51.run (q86.run i)))))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q45 (q48.run (q51.run (q86.run i)))).get) q96 q97 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q35 (q44.run (q48.run (q51.run (q86.run i))))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q58 q86) :);
        have q100 := (@Transfer.Prog.models_push q86.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr q37 (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) (icomp q88
        (hpGet p)) (fun i => ⟨PUnit.unit, q35 (q44.run (q48.run (q51.run (q86.run i))))⟩) (fun i => bucketStd N (upDy (Nat.cast (q2 (q33.run (q44.run (q48.run (q51.run (q86.run i)))))) * (s * L u ^ 2))) ∘ (q45 (q48.run (q51.run
        (q86.run i)))).get :) q99 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q98) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q37 _ y _ (fun i => q52 (q86.run i)) q100 (Rep.reidx q53 q86) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ x _ (fun i => q49 (q51.run (q86.run i))) q101 (Rep.reidx (Rep.reidx q50 q51) q86) :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => tilt N
        (ρ.1.1.2 ρ.1.2) ≤ tilt N (ρ.1.1.2 ρ.2) + 1 / L u) _ _ q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => q0 _ (q34 (q44.run (q48.run (q51.run (q86.run q104))))) _ _ (q87 q104) :); (Transfer.doneBase q86.stage _
        (Transfer.finish _ _ q103 q106) :) :); (Transfer.dischargeProof _ _ _ h _ q85 q108 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q36 q44) q48) q109 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q36 q44) q111 :) :);
        (Transfer.discharge _ _ q47 _ _ q43 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33.stage (Type 1) Type) q114 :) :); (Transfer.dischargeProof _ _ _ bh _ q32 q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q117 :)
      exact Transfer.doneClose _ _ q119); clear x y bh p h; intro capture bh capture p x y h)
  refine (bucket_boundV _ _ (21 / u.L ^ 2) ?_).trans (add_le_add le_rfl c)
  exact le_trans (by exact_mod_cast h) (add_le_add le_rfl bh)

end OAI.NumberTheory.ShaFiniteness.Jets
