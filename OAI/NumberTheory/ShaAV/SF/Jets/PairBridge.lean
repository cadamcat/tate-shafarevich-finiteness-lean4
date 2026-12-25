-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.PShift
public import OAI.NumberTheory.ShaAV.SF.Jets.Finish
public import OAI.NumberTheory.ShaAV.SF.Jets.Walk

/- Modified from ShaFiniteness.Jets.PairBridge; see also credits in ShaFiniteness. -/

/-!
# The p-adic re-expansion bridge

Mount `pair_path` (the finite path comparison) on workshop probes.
Compose the resulting masked divisibilities, using triangularity
to keep high series degrees from influencing low ones.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits NSA Pas Growth

open EC
variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

private lemma low_mem (x : D.S) :
    x ∈ lowRows W.probe (band D.n s) ↔ band D.n s ≤ hval (W.probe x) := by
  (suffices q0 : ∀ (capture : Type) (capture_1 : ℕ) (capture_2 : Port capture (Fin (upDy (Nat.cast capture_1 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (x : capture), (fun (x : capture) => ⌈Nat.cast
     (nat_lit 20) * s * Nat.cast capture_1⌉₊ ≤ (capture_2.get x).val) x ↔ ⌈Nat.cast (nat_lit 20) * s * Nat.cast capture_1⌉₊ ≤ (capture_2.get x).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.S
      let q7 := D.n
      let q11 := ParamV.k u q7 s
      let q14 := ProbeV u q7 s
      let q20 := probe W
      let q24 := band q7 s
      let q25 := lowRows q20 q24
      let q27 : (Hy ℝ) := hnatCast q7
      let q28 := 20 * std s * q27
      have q29 := @instMulHy._proof_1 ℝ Real.instMul (20 * std s) q27
      let q47 := ieval (hpGet q20) x
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q67 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q7 (s * ParamV.L u ^ 2 :)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q5 i) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy
        (Nat.cast (q5 i) * (s * ParamV.L u ^ 2))) :) q8 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q66 := (fun (q17 : Reidx q1) (q18 : ((i : ShelfModel.Sample) → Port (q2 (q17.run i)) (Fin
        (upDy (Nat.cast (q5 (q17.run i)) * (s * ParamV.L u ^ 2)))) :)) (q19 : Rep q17.stage q20 q18) => have q64 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q2 (q17.run (q21.run i))) (q23 : Rep q21.stage x q22) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q17) q21) :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ s)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (20 * std s) _ (fun i => Nat.cast 20 * s)
        (@Transfer.Prog.models_empty q21.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q5 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
        (Rep.reidx q6 q17) q21) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun i => Nat.cast (q5 (q17.run
        (q21.run i)))) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun i => Nat.cast 20 * s * Nat.cast (q5 (q17.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q28) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i =>
        ⌈Nat.cast 20 * s * Nat.cast (q5 (q17.run (q21.run i)))⌉₊) q26 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q5 (q17.run (q21.run i))) * (s * ParamV.L u ^ 2)) :) q37
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q7 (s * ParamV.L u ^ 2 :)) _ q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 (Fin ρ.2)) (HP q4 (HFin q11)) _ q20 _ (fun i => q18 (q21.run i)) q38
        (@Rep.reidx _ _ _ q20 q18 q19 q21) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@lowRows._proof_1 q4 q11 q20 q24) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
        (fun i => Prop) q26 (@Transfer.tr_std q21.stage Type Prop) :); have q42 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q4 (fixed Prop)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (fixed Prop)) q25 (fun i => ⟨⟨PUnit.unit, q2 (q17.run
        (q21.run i))⟩, Prop⟩) (fun i x => ⌈Nat.cast 20 * s * Nat.cast (q5 (q17.run (q21.run i)))⌉₊ ≤ ((q18 (q21.run i)).get x).val) q41 q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ x _ q22 q42 q23 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 (fixed Prop) q25 x) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q25 x) _ (fun i => ⌈Nat.cast 20 * s * Nat.cast (q5
        (q17.run (q21.run i)))⌉₊ ≤ ((q18 (q21.run i)).get (q22 i)).val) (@Transfer.Prog.models_empty q21.stage) q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q5 (q17.run (q21.run i))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q7 (s * ParamV.L u ^ 2 :)) _ q32) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast (q5 (q17.run
        (q21.run i))) * (s * ParamV.L u ^ 2))) :) q26 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q4 q14 q20) _ (@Transfer.Prog.models_push _ _ _ _ _ q20 _ _ q50 (@Rep.reidx _ _ _ q20 q18 q19 q21)) :);
        have q52 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q4 q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q14) (hpGet q20) ((fun i => ⟨⟨PUnit.unit, q2 (q17.run (q21.run i))⟩, Fin (upDy (Nat.cast (q5 (q17.run
        (q21.run i))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q18 (q21.run i)).get) q50 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q4 _ x _ q22 q52 q23 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q14 (hpGet q20) x) _ q53 :); have q55 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q11)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) q47 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q5 (q17.run (q21.run i))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i =>
        (q18 (q21.run i)).get (q22 i)) q48 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 q47) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i =>
        ⌈Nat.cast 20 * s * Nat.cast (q5 (q17.run (q21.run i)))⌉₊) (@Transfer.Prog.models_empty q21.stage) q36 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q47) _ (fun i => ((q18 (q21.run i)).get
        (q22 i)).val) q57 q56 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q62 := (fun (q60 : ShelfModel.Sample) => q0 (q2 (q17.run (q21.run q60))) (q5 (q17.run (q21.run q60))) (q18 (q21.run q60))
        (q22 q60) :); have q63 := (Transfer.finish _ _ (Transfer.tr_iff (x ∈ q25) _ _ _ q46 q59) q62 :); (Transfer.doneBase q21.stage _ q63 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q17) q64 :) :); (Transfer.discharge _ _
        (HP q4 q14) _ _ q16 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :)
      exact Transfer.doneClose _ _ q71); clear x; intro capture capture capture x); rfl

private abbrev bottom : D.script.R := Op.mask (lowRows W.probe (band D.n s))

private lemma bottom_absorb {X} (h : TriV W X) :
    W.bottom * X * W.bottom = W.bottom * X := by
  apply Op.ext
  intro x y g
  rw [bottom, Op.coeff_mul_mask, Op.coeff_mask_mul]
  simp only [low_mem]
  split
  · rfl
  next hy =>
    split
    next hx => exact (of_not_not (fun h' => hy (hx.trans (h _ _ _ h')))).symm
    rfl

variable (v : FinEmb D.K D.arena.p)

private structure Aligned (Y Z : D.script.R) : Prop where
  left : Robust v Y
  right : Robust v Z
  tri : TriV W Z
  error : (W.bottom * (W.shift * Y - Z * W.shift)).DivAt D.n v (10*s*u.P)

private lemma aligned_fixed {X} (h : Robust v X) (t : TriV W X)
    (c : Commute W.shift X) : W.Aligned v X X :=
  ⟨h, h, t, by rw [c.eq, sub_self, mul_zero]; exact Op.divAt_zero⟩

private lemma expand {R : Type} [Ring R] (b V Y Y' Z Z' : R) (h : b*Z*b = b*Z) :
    b * (V * (Y*Y') - Z*Z' * V) =
      b * (V*Y - Z*V) * Y' + b * Z * (b * (V*Y' - Z'*V)) := by
  rw [← mul_assoc (b*Z), h]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private lemma Aligned.mul {W : WorkshopV D s} {v : FinEmb D.K D.arena.p} {Y Z Y' Z'}
    (h : W.Aligned v Y Z) (k : W.Aligned v Y' Z') :
    W.Aligned v (Y * Y') (Z * Z') := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, h.tri.mul k.tri, ?_⟩
  rw [expand W.bottom W.shift Y Y' Z Z' (W.bottom_absorb h.tri)]
  exact (h.error.mul_right k.left.2.1.integral).add (k.error.mul_left
    (((Op.integral_mask _).integralAt v).mul h.right.2.1.integral))

set_option maxHeartbeats 4000000 in
private lemma aligned_raw (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    ∃ a b, W.Aligned (D.script.emb v σ)
      (W.raw F i (S.z i σ) a) (W.raw F i (F.tor i (t i)) b) := by
  have hp := F.site_z S i σ
  have hq := F.site_t i (t i)
  obtain ⟨a,b,ha,hb,h⟩ := (F.table i).pair_path S i rfl ht
  refine ⟨a,b,W.raw_robust F hp ha,W.raw_robust F hq hb,W.raw_tri _ _ _ hq, ?_⟩
  rw [shift, W.probe_both i, raw_mount, raw_mount, ← map_mul, ← map_mul, ← map_sub]
  refine W.divAt_decay _ (fun x y g hne => ?_)
  rw [bottom, Op.coeff_mask_mul] at hne ⊢
  split at hne
  case isFalse => exact (hne rfl).elim
  next hx =>
    rw [if_pos hx, mount_coeff hne, both_apply, both_apply]
    refine ⟨_, (W.low_mem x).mp hx, ?_⟩
    have hj := W.late i h
    (suffices q0 : ∀ (capture : ℕ), (∀ (k : ℕ) (x y : Raw.LeafV u (ParamV.lvl u i) (upDy
       (Nat.cast capture * ParamV.jScale u s i)) k), have V : Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) × Fin k) (CoordV u (ParamV.lvl u i) (upDy
                                                       (Nat.cast capture * ParamV.jScale u s i)) × Fin k) ↥D.K := DFunLike.coe (F := (CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → Matrix (Fin k)
                                                       (Fin k) ↥D.K) →+* Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) × Fin k) (CoordV u (ParamV.lvl u i) (upDy
                                                       (Nat.cast capture * ParamV.jScale u s i)) × Fin k) ↥D.K) (β := fun (x : CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → Matrix (Fin k) (Fin k) ↥D.K) =>
                                                       Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) × Fin k) (CoordV u (ParamV.lvl u i) (upDy
                                                       (Nat.cast capture * ParamV.jScale u s i)) × Fin k) ↥D.K) separate fun (x : CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i))) => translate (Nat.cast
                                                       (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p))) k; norm (E := Cp D.arena.p) (DFunLike.coe (β := fun (x : ↥D.K) => Cp D.arena.p) v (DFunLike.coe (β := fun (x : ↥D.K) => ↥D.K) σ
       ((V * Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast capture * ParamV.jScale u s i)) k - Raw.Table.forward (F.table i) ((F.table i).tor (t i)) b (upDy
       (Nat.cast capture * ParamV.jScale u s i)) k * V) x y)) : Cp D.arena.p) ≤ HPow.hPow (α := ℝ) (Nat.cast (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹ x.2.val) → ∀ (capture_1 : Type) (capture_2 : Port capture_1 (ParamV.Grid u
       (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i)))) (x : capture_1) (capture_3 : Port capture_1 (Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (y : capture_1), norm (E := Cp D.arena.p) (DFunLike.coe (F := FinEmb (↥D.K) D.arena.p) (β := fun (x : ↥D.K) => Cp D.arena.p) (Script.emb (ActDataV.script D) v σ)
       ((HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (ActDataV.script D).K) (Port.infM Port.snd (translate (Nat.cast (D.arena.p.val (p := fun (p : ℕ) =>
       Nat.Prime p))) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) - HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat
       (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (ActDataV.script D).K) (Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b
       (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Port.infM Port.snd (translate (Nat.cast (D.arena.p.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))))) (capture_2.get x, capture_3.get x) (capture_2.get y, capture_3.get y)) : Cp D.arena.p) ≤ HPow.hPow (α := ℝ) (Nat.cast (D.arena.p.val (p := fun (p : ℕ) =>
       Nat.Prime p)))⁻¹ (capture_3.get x).val from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        have q7 := ParamV.instNeZeroNatLvl u i
        have q8 := @ActDataV.nf u D
        have q9 := @ActDataV.gal u D
        let q10 := D.arena.p
        have q11 := primeFact q10
        have q12 := FinEmb._proof_1 q10
        have q13 := FinEmb._proof_2 q10
        have q14 := FinEmb._proof_3 q10
        have q15 := @IntermediateField.charZero _ ℂ _ Complex.instField DivisionRing.toRatAlgebra D.K Rat.instCharZero
        have q16 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q17 := @SubringClass.addSubgroupClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q16)
        let q20 := GermKit.U.standard Type
        let q21 := D.S
        let q24 := fixed (ParamV.Grid u (ParamV.lvl u i))
        let q26 := ParamV.j u q4 s i
        have q27 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q26
        let q31 := q26 ^ (u.dim + 1)
        let q34 := HFin q31
        let q36 := HFin q26
        let q39 := HPadV u.dim q26
        let q42 := StationV u q4 s i
        let q48 := HP q21 q42
        let q52 := ActDataV.script D
        let q56 := ParamV.k u q4 s
        let q59 := ProbeV u q4 s
        let q65 := HP q21 q59
        let q70 := ProdObj q42 q59
        let q71 := HMatrix q70 q70 q52.K
        have q72 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q16)
        have q73 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q72
        have q74 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q73
        let q75 : (Obj.El q71) := hpInflate hpSnd (shiftMat D s)
        let q76 : (Obj.El (HMatrix (WheelIdx D s i) (WheelIdx D s i) ↥D.K)) := rawMat F i (S.z i σ) a
        let q77 := q75 * q76
        let q78 : (Obj.El (HMatrix (WheelIdx D s i) (WheelIdx D s i) ↥D.K)) := rawMat F i (Raw.Factory.tor F i (t i)) b
        let q79 := q78 * q75
        let q80 := q77 - q79
        let q81 := hpGet (station W i)
        let q82 := ieval q81 x
        let q83 := hpGet (probe W)
        let q84 := ieval q83 x
        let q85 := ipair q82 q84
        let q86 := ieval q81 y
        let q87 := ieval q83 y
        let q88 := ipair q86 q87
        let q89 := HMatrix.entry q80 q85 q88
        have q90 := @Op.vn._proof_1 ↥D.K (IntermediateField.toField D.K) q10 (Script.emb q52 v σ) q89
        have q91 := @HMatrix.entry._proof_1 q70 q70 q52.K q80 q85 q88
        have q111 := @HMatrix.instSubEl._proof_1 q70 q70 q52.K ((IntermediateField.toField D.K).toDivisionRing.toAddCommGroup.toSub) q77 q79
        have q112 := @HMatrix.mul._proof_1 q70 q70 q70 q52.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q75 q76
        have q113 := @instHIdxProdObj._proof_1 q42 q59 instHIdxProdObj (instHIdxHFin q56)
        have q114 := @instHIdxProdObj._proof_1 q24 q39 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u (ParamV.lvl u i))) instHIdxProdObj
        have q115 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u (ParamV.lvl u i)) GridV.instFintype
        have q118 := @instHIdxProdObj._proof_1 q34 q36 (instHIdxHFin q31) (instHIdxHFin q26)
        have q129 := @hpInflate._proof_1 q70 q59 q52.K (ZeroMemClass.zero D.K) hpSnd (shiftMat D s)
        have q139 := @HMatrix.mul._proof_1 q70 q70 q70 q52.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q78 q75
        have q140 := @rawMat._proof_1 u D s F i (Raw.Factory.tor F i (t i)) b
        let q176 := hval q84
        have q181 := fun (q173 : ShelfModel.Stage) => have q179 := (fun (q174 : ShelfModel.Sample → ℕ) (q175 : Rep q173 q176 q174) => have q177 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q176 _ q174
          (@Transfer.Prog.models_empty q173) q175 :); have q178 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => (Nat.cast q10.val)⁻¹ ^ ρ.2 : ((_ : PUnit.{1}) × ℕ → ℝ)) :) _ (fixed ℝ) _ q177 (@Transfer.tr_std q173 Type ℝ) :);
          (Transfer.doneBase q173 _ q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q173 Type ℕ) q179 :)
        let q185 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q176
        have q186 := Transfer.doneClose _ _ q181
        have q205 := fun (q1 : ShelfModel.Stage) => have q203 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q201 := (fun (q5 : Reidx q1) (q6 : (∀ (i_1 : ShelfModel.Sample) (k : ℕ) (x y : Raw.LeafV u (ParamV.lvl u i) (upDy
          (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) k), have V : Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) × Fin k) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast (q2
                                                                    (q5.run i_1)) * ParamV.jScale u s i)) × Fin k) ↥D.K := DFunLike.coe separate fun (x : CoordV u (ParamV.lvl u i) (upDy (Nat.cast (q2
                                                                    (q5.run i_1)) * ParamV.jScale u s i))) => translate (Nat.cast q10.val) k; ‖DFunLike.coe v (DFunLike.coe σ ((V * Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast
          (q2 (q5.run i_1)) * ParamV.jScale u s i)) k - Raw.Table.forward (F.table i) ((F.table i).tor (t i)) b (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) k * V) x y))‖ ≤ (Nat.cast q10.val)⁻¹ ^ x.2.val :)) =>
          have q23 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q24 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
          (@Transfer.Prog.models_empty q5.stage) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i_1 => upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q5.stage) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i_1 => upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q30) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q34 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q33 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q36 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) q35 (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :);
          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q39 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q25 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :); have q199 := (fun
          (q18 : ShelfModel.Sample → Type) (q19 : Rep q5.stage q21 q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q21 _ q18 (@Transfer.Prog.models_empty q5.stage) q19 :); have q43 := (Transfer.Prog.models_push _
          (fun ρ => Type) q20 _ q42 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q22 q41 :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q43 :); have q198 := (fun (q45 : Reidx q5.stage) (q46 : ((i_1 : ShelfModel.Sample) → Port (q18 (q45.run i_1)) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run i_1))) * ParamV.jScale u s i))) :)) (q47 : Rep q45.stage (station W i) q46) => have q196 := (fun
          (q49 : Reidx q45.stage) (q50 : (i : ShelfModel.Sample) → q18 (q45.run (q49.run i))) (q51 : Rep q49.stage x q50) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q21 _ (fun i => q18 (q45.run (q49.run i)))
          (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q19 q45) q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run (q45.run (q49.run i))))
          (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q45) q49) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q54 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => upDy (Nat.cast (q2 (q5.run (q45.run (q49.run i)))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q49.stage) q55 :);
          have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q59 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q45.run
          (q49.run i)))) * (s * ParamV.L u ^ 2))) :) q53 q58 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q60 :); have q195 := (fun (q62 : Reidx q49.stage) (q63 : ((i : ShelfModel.Sample) → Port (q18 (q45.run
          (q49.run (q62.run i)))) (Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run i))))) * (s * ParamV.L u ^ 2)))) :)) (q64 : Rep q62.stage (probe W) q63) => have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q45) q49) q62 :);
          have q194 := (fun (q67 : Reidx q62.stage) (q68 : (i : ShelfModel.Sample) → q18 (q45.run (q49.run (q62.run (q67.run i))))) (q69 : Rep q67.stage y q68) => have q92 := (@Transfer.tr_std q67.stage Type (ParamV.Grid u
          (ParamV.lvl u i)) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q24 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q67.stage) q92 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q45) q49) q62) q67)) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))
          (@Transfer.Prog.models_empty q67.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q67.stage) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q95) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q96 :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q34 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q67.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q36 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i))) q98 (@Transfer.Prog.rep_readType _ _ _ _ _ q95) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q20 _ q39 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) :) q93 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q42 _ (fun i_1 =>
          ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q67.stage) q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q45) q49) q62) q67)) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q56 _ (fun i => upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q67.stage) q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q59 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2))) :) q103 q106 :);
          have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q70 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q67.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q70 _ (fun i_1 => (ParamV.Grid u
          (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q109 q108 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ q115 _
          (@Transfer.Prog.models_empty q67.stage) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q24) _ idxFin _ (fun i_1 => inferInstance) q101 q116 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 q31) _ q96 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q34) _ idxFin _ (fun i_1 => inferInstance) q99 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 q26) _ q95 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q36) _ idxFin _ (fun i_1 => inferInstance) q120 q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
          Fintype ρ.1.2) (FintObj q39) _ idxFin _ (fun i_1 => inferInstance) q117 (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q122) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q42) _ idxFin _ (fun i_1 =>
          inferInstance) q107 (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q123) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q56) _ q105 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q59) _ idxFin _ (fun i => inferInstance) q124 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q70 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q110 q108 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q70) _ idxFin _ (fun i_1 => inferInstance) q127
          (Transfer.Prog.rep_read _ _ _ _ _ q113 _ q126) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q42 q59) _ q107 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q59 _ (fun i => Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2))) :) q109 q106 :); have q132 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2)
          (HP q70 q59) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q70) q59) hpSnd ((fun i_1 => ⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => Port.snd) q131 q130 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@shiftMat._proof_1 u D s) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q45) q49) q62) q67)) :);
          have q134 := (@Transfer.Prog.models_push q67.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 q52.K) (HMatrix q59 q59 q52.K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => Port ρ.1.2 ρ.2) (HP q70 q59) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q70) q59) hpSnd) (shiftMat D s) ((fun i_1 =>
          ⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Port.snd⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2)) :) ((fun i => translate (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2))) : ((i : ShelfModel.Sample) → Matrix (Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) q132 q133 :); have q135 := (@Transfer.Prog.models_push q67.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q70) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q20
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q70) q70) q70) idxFin) q75 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)) :) ((fun i_1 => Port.infM Port.snd (translate (Nat.cast q10.val) (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) : ((i_1 : ShelfModel.Sample) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) q52.K :)) :) q128
          (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q134) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F i (S.z i σ) a) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q45) q49) q62) q67)) :); have q137 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) q71 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q70)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q20 Transfer.Prog.empty q70) q70) q70) idxFin) q75) q76 ((fun i_1 => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, Port.infM Port.snd (translate (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K)) :) (fun i_1 => Raw.Table.forward (F.table i)
          (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q135 q136 :);
          have q138 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 q52.K) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q70) q70) q77 ((fun i_1 => ⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => Port.infM Port.snd (translate (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) * Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run
          (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q110 (Transfer.Prog.rep_read _ _ _ _ _ q112 _ q137) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ q140 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q45) q49) q62) q67)) :); have q142 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q70)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q20 Transfer.Prog.empty q70) q70) q70) idxFin) q78 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)) :) (fun i_1 =>
          Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q128 q141 :); have q143 := (@Transfer.Prog.models_push q67.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K)
          (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) q71 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K) q71 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q70) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q70) q70) q70) idxFin) q78) q75 ((fun i_1 => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 q52.K)) :) ((fun i_1 => Port.infM Port.snd (translate
          (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) : ((i_1 : ShelfModel.Sample) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) q52.K :)) :) q142
          (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q134) :); have q144 := (@Transfer.Prog.models_push q67.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 q52.K) q71
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 q52.K) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q20 Transfer.Prog.empty q70) q70) q77) q79 ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Port.infM Port.snd (translate (Nat.cast q10.val)
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) * Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K)) :) (fun i_1 => Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast
          (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) * Port.infM Port.snd (translate
          (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) :) q138 (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q143) :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.2 ρ.2 q52.K) q71 _ q80 _ (fun i_1 => Port.infM Port.snd (translate (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) * Raw.Table.forward (F.table i)
          (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) - Raw.Table.forward
          (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) * Port.infM Port.snd (translate (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) :) q110
          (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q144) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q21 _ (fun i => q18 (q45.run (q49.run (q62.run (q67.run i))))) (@Transfer.Prog.models_empty q67.stage)
          (Rep.reidx q66 q67) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q42 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) :) q146 q102 :); have q148 := (Rep.reidx (@Rep.reidx _ q48 _ _ _
          (@Rep.reidx _ q48 _ _ q46 q47 q49) q62) q67 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q48 _ (station W i) _ (fun i => q46 (q49.run (q62.run (q67.run i)))) q147 q148 :);
          have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q21 q42 (station W i)) _ q149 :); have q151 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q21 q42)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q21) q42) q81 ((fun i_1 => ⟨⟨PUnit.unit, q18 (q45.run (q49.run (q62.run
          (q67.run i_1))))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q46 (q49.run (q62.run (q67.run i_1)))).get) q147 q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q21 _ x _ (fun i => q50 (q62.run (q67.run i))) q151 (Rep.reidx (Rep.reidx q51 q62) q67) :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 q42 q81 x) _ q152 :);
          have q154 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q20 Transfer.Prog.empty q42) q59) q82 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q46 (q49.run (q62.run (q67.run i_1)))).get (q50 (q62.run (q67.run i_1)))) q107 q153 :);
          have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q21 q59 (probe W)) _ (@Transfer.Prog.models_push _ _ _ q65 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q20 _ q59 _ _ q146 q106) (@Rep.reidx _ q65 _ _ q63 q64 q67)) :);
          have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q59 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i)))))) * (s * ParamV.L u ^ 2))) :) q146 q106 :);
          have q157 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q21 q59) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q20 Transfer.Prog.empty q21) q59) q83 ((fun i => ⟨⟨PUnit.unit, q18 (q45.run (q49.run (q62.run (q67.run i))))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q63 (q67.run i)).get) q156 q155 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q21 _ x _
          (fun i => q50 (q62.run (q67.run i))) q157 (Rep.reidx (Rep.reidx q51 q62) q67) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 q59 q83 x) _ q158 :); have q160 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q59 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q42) q59) q82) q84 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (q46 (q49.run (q62.run (q67.run i_1)))).get (q50 (q62.run (q67.run i_1)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q63 (q67.run i)).get
          (q50 (q62.run (q67.run i)))) q154 q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q42 q59 q82 q84) _ q160 :); have q162 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K) (fun ρ => ρ.1.1.2) q70 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 q52.K) q71 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q70) q70) q80) q85 ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Port.infM Port.snd
          (translate (Nat.cast q10.val) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) * Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) - Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2
          (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) * Port.infM Port.snd (translate (Nat.cast q10.val)
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K)) :) (fun i_1 => ((q46 (q49.run
          (q62.run (q67.run i_1)))).get (q50 (q62.run (q67.run i_1))), (q63 (q67.run i_1)).get (q50 (q62.run (q67.run i_1))))) q145 q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q21 _ y _ q68 q151 q69 :);
          have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 q42 q81 y) _ q163 :); have q165 := (@Transfer.Prog.models_push q67.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q42 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q42) q59) q86 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run
          (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q46 (q49.run (q62.run (q67.run i_1)))).get (q68 i_1)) q107 q164 :);
          have q166 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q21 _ y _ q68 q157 q69 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q21 q59 q83 y) _ q166 :); have q168 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q59 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q42 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q42) q59) q86) q87 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (q46 (q49.run (q62.run (q67.run i_1)))).get (q68 i_1)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q63 (q67.run i)).get
          (q68 i)) q165 q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q42 q59 q86 q87) _ q168 :); have q170 := (@Transfer.Prog.models_push q67.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q70 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K) (fun ρ => ρ.1.1.2) q70
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 q52.K) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q20 Transfer.Prog.empty q70) q70) q80) q85) q88 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Port.infM Port.snd (translate (Nat.cast q10.val)
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2)))) * Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) - Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2
          (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))) * Port.infM Port.snd (translate (Nat.cast q10.val)
          (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ 2))))⟩, ((q46 (q49.run (q62.run (q67.run i_1)))).get (q50 (q62.run (q67.run i_1))), (q63 (q67.run i_1)).get (q50 (q62.run
          (q67.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 q52.K) × ρ.1.1.2)) :) (fun i_1 => ((q46 (q49.run (q62.run (q67.run i_1)))).get (q68 i_1), (q63 (q67.run i_1)).get
          (q68 i_1))) q162 q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ q89 _ (fun (i_1 : ShelfModel.Sample) => (HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run
          (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) q52.K) (Port.infM Port.snd (translate (Nat.cast (q10.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) - HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run
          (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) q52.K) (Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Port.infM Port.snd (translate (Nat.cast (q10.val (p := fun
          (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))))) (Port.get (q46 (q49.run (q62.run (q67.run i_1)))) (q50 (q62.run
          (q67.run i_1))), Port.get (q63 (q67.run i_1)) (q50 (q62.run (q67.run i_1)))) (Port.get (q46 (q49.run (q62.run (q67.run i_1)))) (q68 i_1), Port.get (q63 (q67.run i_1)) (q68 i_1)) :) (@Transfer.Prog.models_empty q67.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q170) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Op.vn (Script.emb q52 v σ) q89) _ (fun (i_1 : ShelfModel.Sample) => norm (E := Cp q10) (DFunLike.coe (β := fun
          (x : ↥D.K) => Cp q10) (Script.emb q52 v σ) ((HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat
          (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat
          (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) q52.K) (Port.infM Port.snd
          (translate (Nat.cast (q10.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (Raw.Table.forward (F.table i)
          (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat
          (nat_lit 2))))) - HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
          ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
          (q62.run (q67.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) q52.K) (Raw.Table.forward (F.table i)
          (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Port.infM Port.snd (translate (Nat.cast (q10.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
          (q67.run i_1)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))))) (Port.get (q46 (q49.run (q62.run (q67.run i_1)))) (q50 (q62.run (q67.run i_1))), Port.get (q63 (q67.run i_1)) (q50 (q62.run (q67.run i_1)))) (Port.get (q46
          (q49.run (q62.run (q67.run i_1)))) (q68 i_1), Port.get (q63 (q67.run i_1)) (q68 i_1))) : Cp q10) :) (@Transfer.Prog.models_empty q67.stage) (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q171) :);
          have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q56 q84) _ (@Transfer.Prog.models_push _ _ _ _ _ q84 _ _ q105 q159) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q176 _ (fun i => ((q63
          (q67.run i)).get (q50 (q62.run (q67.run i)))).val) (@Transfer.Prog.models_empty q67.stage) q182 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q181) _ q183 :); have q187 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => (Nat.cast q10.val)⁻¹ ^ ρ.2) q185 (fixed ℝ) q186 :) _ ((fun i => (Nat.cast q10.val)⁻¹ ^ ((q63 (q67.run i)).get (q50 (q62.run
          (q67.run i)))).val : (ShelfModel.Sample → ℝ)) :) q172 q184 :); have q188 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q187 :);
          have q192 : (∀ (q189 : ShelfModel.Sample), norm (E := Cp q10) (DFunLike.coe (β := fun (x : ↥D.K) => Cp q10) (Script.emb q52 v σ) ((HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run
            (q49.run (q62.run (q67.run q189)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
            (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
            (q67.run q189)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run
            (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) q52.K) (Port.infM Port.snd (translate (Nat.cast (q10.val (p := fun (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
            (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (Raw.Table.forward (F.table i) (S.z i σ) a (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * ParamV.jScale u s i)) (upDy
            (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) - HMul.hMul (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run
            (q62.run (q67.run q189)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run
            (q45.run (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
            (q67.run q189)))))) * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q45.run
            (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) q52.K) (Raw.Table.forward (F.table i) (Raw.Factory.tor F i (t i)) b (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run
            (q67.run q189)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Port.infM Port.snd (translate (Nat.cast (q10.val (p := fun
            (p : ℕ) => Nat.Prime p))) (upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))))) (Port.get (q46 (q49.run (q62.run (q67.run q189)))) (q50 (q62.run
            (q67.run q189))), Port.get (q63 (q67.run q189)) (q50 (q62.run (q67.run q189)))) (Port.get (q46 (q49.run (q62.run (q67.run q189)))) (q68 q189), Port.get (q63 (q67.run q189)) (q68 q189))) : Cp q10) ≤ HPow.hPow (α := ℝ) (Nat.cast
            (q10.val (p := fun (p : ℕ) => Nat.Prime p)))⁻¹ (Fin.val (n := upDy (Nat.cast (q2 (q5.run (q45.run (q49.run (q62.run (q67.run q189)))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) (Port.get (q63 (q67.run q189)) (q50 (q62.run
            (q67.run q189))))) :) := (fun (q189 : ShelfModel.Sample) => let q190 := (q49.run (q62.run (q67.run q189)) :); (q0 _ (q6 (q45.run q190)) (q18 (q45.run q190)) (q46 q190) (q50 (q62.run (q67.run q189))) (q63 (q67.run q189))
          (q68 q189) :) :); (Transfer.doneBase q67.stage _ (Transfer.finish _ _ q188 q192) :) :); (Transfer.discharge _ _ _ _ _ q66 q194 :) :); (Transfer.discharge _ _ q65 _ _ q61 q195 :) :); (Transfer.discharge _ _ _ _ _
          (Rep.reidx q19 q45) q196 :) :); (Transfer.discharge _ _ q48 _ _ q44 q198 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q199 :) :); (Transfer.dischargeProof _ _ _ hj _
          (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q201 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q203 :)
        exact Transfer.doneClose _ _ q205); clear x y hx hne hj; intro capture hj capture capture x capture y)
    rw [snd_separate]
    exact hj _ _ _

private lemma aligned_ride (σ : D.script.Br)
    {P Q : u.Index → D.arena.Zone} {a b : F.Paths}
    (h : ∀ i, W.Aligned v (W.raw F i (P i) (a i)) (W.raw F i (Q i) (b i))) :
    W.Aligned v (W.ride F l S σ P a) (W.ride F l S σ Q b) := by
  unfold ride
  induction wheelV u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact W.aligned_fixed v (robust_gate ..) (TriV.gate _) (mount_comm_gate _)
  | cons i _ ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      mul_assoc (W.term F l S i (Q i) _)]
    refine Aligned.mul ?_ ih
    unfold term
    refine Aligned.mul (Aligned.mul ?_ (h i)) ?_
    · exact W.aligned_fixed v (W.bend_robust l S i v).inverse (W.bend_inv_tri l S i)
        (W.probe_bend_inv ..)
    · exact W.aligned_fixed v (W.bend_robust l S i v) (W.bend_tri l S i) (W.probe_bend ..)

lemma bridge (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    PBridgeV W F.arch l S (W.hub F l S σ) (D.script.emb v σ) σ t := by
  choose a b hab using fun i => W.aligned_raw F S i v σ t ht
  have r := W.aligned_ride F l S (D.script.emb v σ) σ hab
  have hp i := F.site_z S i σ
  have hq i := F.site_t i (t i)
  exact ⟨_, _, _, _, W.endpoint F l S σ t, W.center_at F l S σ _ hq _,
    W.close F l S σ _ hp a, r.left.2,
    W.close F l S σ _ hq b, r.right.2, W.shift_translate _, r.error⟩

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
