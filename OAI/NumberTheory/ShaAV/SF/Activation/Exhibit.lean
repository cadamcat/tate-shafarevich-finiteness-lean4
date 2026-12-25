-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Activation.Channels
public import OAI.NumberTheory.ShaAV.SF.Activation.Critical
public import OAI.NumberTheory.ShaFiniteness.Activation.Extract
public import OAI.NumberTheory.ShaAV.SF.Activation.Offset
public import OAI.NumberTheory.ShaFiniteness.Fee.WebPrice
public import OAI.NumberTheory.ShaFiniteness.Gauge.Buckets
public import OAI.NumberTheory.ShaFiniteness.Gauge.Vane
import OAI.NumberTheory.ShaFiniteness.FS.Full

/- Modified from ShaFiniteness.Activation.Exhibit; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

open Stage.Obj OAI.NumberTheory.RankCircuits.NSA

lemma gauge_stable (ok : w.gauge.OK) {X : c.Cut} (h : c.P.Fresh w.probe X) :
    (c.P.act (w.gauge.G 0)).Stable X :=
  h (ok.Ggood 0).rat (ok.Gpure 0) fun _ => ⟨_, rfl⟩

lemma gauge_fix (ok : w.gauge.OK) {x : c.Flag} (h : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp (c.P.act (w.gauge.G 0)) x = x :=
  warp_eq fun t => c.gauge_stable w ok (h t)

lemma separates_racks : (c.racks w N).Separates c.critical.stock c.critical.debt :=
  (c.P.block_ortho _).separates (c.S.integral_block c.slot _ _) (c.P.sum_block _)

lemma rack_inf {X : c.Cut} (h : c.P.Fresh w.probe X) (i) :
    (c.racks w N).block i ⊓ X = (c.P.block (w.label N) i).map X :=
  (inf_comm ..).trans
    (Hom.map_eq_inf ((c.P.block_ortho _).sq i)
      (h.vert (Op.rat_block ..) (Op.pure_block ..) (.block ..))).symm

lemma equal_rack_fee (dvd : std N ∣ u.k d.n (scale c.q))
    {X : c.Cut} (h : c.P.Fresh w.probe X) (i j) :
    c.critical.debt ((c.racks w N).block i ⊓ X) =
    c.critical.debt ((c.racks w N).block j ⊓ X) := by
  obtain ⟨π,e,hp⟩ := Op.perm_bucket (K := d.K) (G := Gate) w.probe dvd i j
  rw [c.rack_inf w N h, c.rack_inf w N h]
  exact congrArg Neg.neg (c.S.price_block_eq c.slot (w.label N) e
    (h.vert (Op.rat_perm ..) (Op.pure_perm ..) hp) _)

lemma gauge_pres (ok : w.gauge.OK) (i) :
    (c.P.act (w.gauge.G 0)).map ((c.racks w N).block i) ≤
      (c.racks w N).mask (Set.Ici i) := by
  rw [← Blocks.mask_singleton]
  refine c.P.map_blocks_mask (ok.Ggood 0).rat fun σ x y g hn => ?_
  have h := w.gauge.triangular σ hn
  change hval (w.probe y) ≤ hval (w.probe x) at h
  unfold WorkshopV.label
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Pas.Port capture_1 (Fin (upDy (Nat.cast capture * (scale c.q * L u ^ OfNat.ofNat (nat_lit 2))))))
     (y x : capture_1), (capture_2.get y).val ≤ (capture_2.get x).val → Membership.mem (γ := Set (Fin N)) {i} ((bucketStd N (upDy (Nat.cast capture * (scale c.q * L u ^ OfNat.ofNat (nat_lit 2)))) ∘ capture_2.get) y) → (bucketStd N (upDy
     (Nat.cast capture * (scale c.q * L u ^ OfNat.ofNat (nat_lit 2)))) ∘ capture_2.get) x ∈ Set.Ici i from (by
      rename_i qi1 qi2 qi3
      set_option backward.isDefEq.respectTransparency false in
      let q4 := d.n
      let q7 := d.S
      let q11 := k u q4 (scale c.q)
      let q14 := ProbeV u q4 (scale c.q)
      let q20 := Pas.HP q7 q14
      let q21 := WorkshopV.probe w
      let q28 := Pas.hpGet q21
      let q29 := ieval q28 y
      let q41 := HFin q11
      let q45 := ieval q28 x
      let q54 := bucket N q11
      have q55 := @icomp._proof_1 q7 q41 (fixed (Fin N)) q54 (Pas.hpGet q21)
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (scale c.q * L u ^ 2 :)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 i) * (scale c.q * L u ^ 2)) :)
        (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q81 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * (scale c.q * L u ^ 2))) :) q8 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Pas.Port ρ.1.2 ρ.2) _ _ q15 :); have q80 := (fun (q17 : Reidx q1) (q18 : ((i : ShelfModel.Sample) → Pas.Port (q5 (q17.run i)) (Fin
        (upDy (Nat.cast (q2 (q17.run i)) * (scale c.q * L u ^ 2)))) :)) (q19 : Rep q17.stage q21 q18) => have q78 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → q5 (q17.run (q22.run i))) (q24 : Rep q22.stage y q23) =>
        have q76 := (fun (q25 : Reidx q22.stage) (q26 : (i : ShelfModel.Sample) → q5 (q17.run (q22.run (q25.run i)))) (q27 : Rep q25.stage x q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
        (q17.run (q22.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q22) q25) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (scale c.q * L u ^ 2 :)) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 (q17.run (q22.run (q25.run i)))) * (scale c.q * L u ^ 2)) :) (@Transfer.Prog.models_empty q25.stage) q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q17.run (q22.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q22) q25) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run i)))) * (scale c.q * L u ^ 2))) :) q33
        (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q35 := (Rep.reidx (@Rep.reidx _ q20 _ q21 q18 q19 q22) q25 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Pas.Port ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q22.run
        (q25.run i))) q34 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Pas.hpGet._proof_1 q7 q14 q21) _ q36 :); have q38 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr q7 q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q14) q28 ((fun i => ⟨⟨PUnit.unit, q5
        (q17.run (q22.run (q25.run i)))⟩, Fin (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run i)))) * (scale c.q * L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q18 (q22.run
        (q25.run i))).get) q34 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ y _ (fun i => q23 (q25.run i)) q38 (Rep.reidx q24 q25) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q7 q14 q28 y) _ q39 :); have q42 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q41 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) q29 ((fun i =>
        ⟨PUnit.unit, upDy (Nat.cast (q2 (q17.run (q22.run (q25.run i)))) * (scale c.q * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q18 (q22.run (q25.run i))).get (q23 (q25.run i))) q32 q40 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 q29) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q29) _ (fun i => ((q18 (q22.run (q25.run i))).get (q23 (q25.run i))).val)
        (@Transfer.Prog.models_empty q25.stage) q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ x _ q26 q38 q27 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q14 q28 x) _ q46 :);
        have q48 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q41 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) q45 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q17.run
        (q22.run (q25.run i)))) * (scale c.q * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q18 (q22.run (q25.run i))).get (q26 i)) q32 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q11 q45) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q45) _ (fun i => ((q18 (q22.run (q25.run i))).get (q26 i)).val) q44 q49 :); have q51 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q50 :); have q75 := (fun (q52 : Reidx q25.stage) (q53 : ∀ (i : ShelfModel.Sample), ((q18 (q22.run (q25.run (q52.run i)))).get (q23 (q25.run (q52.run i)))).val ≤ ((q18 (q22.run (q25.run (q52.run i)))).get
        (q26 (q52.run i))).val) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 (q17.run (q22.run (q25.run (q52.run i))))) * (scale c.q * L u ^ 2)) :)
        (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (scale c.q * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q52.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q22) q25) q52))) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q17) q22) q25) q52 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q17.run (q22.run (q25.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q41 _ (fun i => Fin (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run (q52.run i))))) * (scale c.q * L u ^ 2))) :) q59 q57 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q60 (@Transfer.tr_std q52.stage Type (Fin N)) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (@bucket._proof_1 _ qi3 q11) _ q56 :); have q63 := (@Transfer.Prog.models_push q52.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q41 (fixed (Fin N))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q7) q41) (fixed (Fin N))) q54 ((fun i => ⟨⟨⟨PUnit.unit, q5 (q17.run (q22.run (q25.run (q52.run i))))⟩, Fin (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run
        (q52.run i))))) * (scale c.q * L u ^ 2)))⟩, Fin N⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i => bucketStd N (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run
        (q52.run i))))) * (scale c.q * L u ^ 2))) :) q61 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@Pas.hpGet._proof_1 q7 q41 q21) _ (@Transfer.Prog.models_push _ _ _ _ _ q21 _ _ q60 (@Rep.reidx _ q20 _ q21 _ q35 q52)) :);
        have q65 := (@Transfer.Prog.models_push q52.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q7 q41) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q41 (fixed (Fin N))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q41) (fixed (Fin N))) q54) (Pas.hpGet q21) ((fun i =>
        ⟨⟨⟨⟨PUnit.unit, q5 (q17.run (q22.run (q25.run (q52.run i))))⟩, Fin (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run (q52.run i))))) * (scale c.q * L u ^ 2)))⟩, Fin N⟩, bucketStd N (upDy (Nat.cast (q2 (q17.run (q22.run (q25.run
        (q52.run i))))) * (scale c.q * L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q18 (q22.run (q25.run (q52.run i)))).get) q63 q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((ActDataV.script d).S) _ (fun i => q5 (q17.run (q22.run (q25.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q58 :);
        have q67 := (@Transfer.Prog.models_push q52.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr (ActDataV.script d).S (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty (ActDataV.script d).S) (icomp q54 (Pas.hpGet q21)) (fun i => ⟨PUnit.unit, q5 (q17.run (q22.run (q25.run (q52.run i))))⟩) (fun i => bucketStd N (upDy (Nat.cast (q2 (q17.run (q22.run
        (q25.run (q52.run i))))) * (scale c.q * L u ^ 2))) ∘ (q18 (q22.run (q25.run (q52.run i)))).get :) q66 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q65) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
        ((ActDataV.script d).S) _ y _ (fun i => q23 (q25.run (q52.run i))) q67 (Rep.reidx (Rep.reidx q24 q25) q52) :); have q69 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) × ρ.1.2) =>
        Membership.mem (γ := Set (Fin N)) {i} (ρ.1.2 ρ.2)) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) ((ActDataV.script d).S) _ x _ (fun i => q26 (q52.run i)) q67 (Rep.reidx q27 q52) :);
        have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ρ.2 ∈ Set.Ici i) _ _ q70 :); have q73 := (fun (q72 : ShelfModel.Sample) => q0 _ _ _ _ _ (q53 q72) :); have q74 := (Transfer.finish _ _
        (Transfer.tr_arrow _ _ _ _ q69 q71) q73 :); (Transfer.doneBase q52.stage _ q74 :) :); (Transfer.dischargeProof _ _ _ h _ q51 q75 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q17) q22) q76 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q17) q78 :) :); (Transfer.discharge _ _ q20 _ _ q16 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :)
      exact Transfer.doneClose _ _ q85); clear x y hn h; intro capture capture capture y x h)
  exact fun he => le_trans (Set.mem_singleton_iff.mp he).ge (bucketStd_mono h)

omit [TapeTheory] [FlagTheory] in
private lemma many_small (dvd : 64 ∣ N) :
    ∃ I : Finset (Fin N), Fintype.card (Fin N) ≤ 64 * I.card ∧
      ∀ i ∈ I, -3*C0 ≤ -(2*C0) + tilt N i ∧ 2*C0 + tilt N i ≤ 2*C0 := by
  let j : Fin N := ⟨N/64, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  refine ⟨Finset.Iio j, ?_, ?_⟩
  · rw [Fintype.card_fin, Fin.card_Iio]
    exact (Nat.mul_div_cancel' dvd).ge
  intro i hi
  refine ⟨?_, add_le_of_nonpos_right (tilt_nonpos _)⟩
  have h : 64 * i.val ≤ N := (Nat.mul_le_mul_left 64
    ((Finset.mem_Iio.mp hi).le : i.val ≤ N/64)).trans (Nat.mul_div_le _ _)
  have : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold tilt r0 C0
  field_simp
  linarith [show 64 * (i.val:ℝ) ≤ N by exact_mod_cast h]

lemma exhibit (ok : w.gauge.OK) (dvd : std N ∣ u.k d.n (scale c.q)) (many : 64 ∣ N)
    {x : c.Flag} (hx : SimpleOn c.critical.stock x) (h : ∀ t, c.P.Fresh w.probe (cut x t)) :
    tally c.critical.balance x (-(2*C0)) (2*C0) ≤
      64 * tally c.critical.balance
        (warp (c.P.act (w.gauge.G 0)) (cadd x (c.offset w N))) (-3*C0) (2*C0) := by
  have k := c.fits_racks w N h
  rw [offset, ← k.add_eq_cadd, c.critical.balance_eq]
  obtain ⟨I,hi,ht⟩ := many_small N many
  have b := ok.bijective c.P.toBAction
  unfold warp warpIso
  rw [dif_pos b]
  letI : LinearOrder (Fin N) := inferInstanceAs (LinearOrder (Fin N)ᵒᵈ)
  refine tally_extract c.goodCost (c.separates_racks w N) hx k
    (fun t i j => (c.equal_rack_fee w N dvd (h t) i j).le)
    (Hom.rIso _ b).embed ?_ (c.gauge_pres w N ok)
    (fun t => (c.gauge_stable w ok (h t)).map_eq b.1) (tilt N) _ _ _ _ I hi ht
  intro X
  exact (c.full.rational (ok.Ggood 0).rat _ _).map

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
