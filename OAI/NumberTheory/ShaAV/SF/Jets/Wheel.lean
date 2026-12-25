-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Frame
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaAV.SF.Jets.Transmit
public import OAI.NumberTheory.ShaFiniteness.Jets.Wheel

/- Modified from ShaFiniteness.Jets.Wheel; see also credits in ShaFiniteness. -/

/-!
## The forward operator

We multiply the (twisted) transfers in a fixed order, then include
the inverse of the branch permutation on the right.

This file records the construction and basic triangularity and unit
properties. The proof of the specification breaks up into two parts:
global and local. The global part establishes
the comparisons for *arbitrary* fixed paths beginning at given sites.
The local part uses these for paths suitably chosen at the place in
question to conclude the full `SpecsV`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC NSA Pas Jets Filter

variable {u : ParamV} {M : Type}

section
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
  (S : SwitchV A M)

def SwitchV.gatesV (l : LayoutV u M) (i : u.Index) :=
  Jets.gatesV A l (u.lvl_dvd i) (S.β i)

end

namespace Jets

namespace Raw.Factory
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    (F : Factory A)

abbrev Path (i : u.Index) := (F.table i).Path
abbrev Paths := ∀ i, F.Path i

def quiet : F.Paths := fun i => (F.table i).still

def tor (i : u.Index) (t : u.Γ) := (F.table i).tor t

lemma site_t (i t) : (F.table i).Site (F.tor i t) := (F.table i).site_tor t

lemma site_z (S : SwitchV A M) (i σ) : (F.table i).Site (S.z i σ) :=
  (F.table i).site_z S i rfl σ

end Raw.Factory

def wheelV (u : ParamV) : List u.Index :=
  none :: ((List.finRange u.cap).map some)

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

section
variable (i : u.Index) (P : D.arena.Zone) (a : F.Path i)

def bend : D.script.R := Op.inflate (W.station i) (twistV u _ _ (S.gatesV l i))

def raw : D.script.R := Op.inflate (W.both i)
  (Op.ofMatrix (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Raw.LeafV u
    (ParamV.lvl u i) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Raw.Table.forward (F.table i) P a (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i)) (upDy
    (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (ProdObj (StationV u D.n s i) (ProbeV u D.n s)) (ProdObj (StationV u D.n s i)
    (ProbeV u D.n s)) (ActDataV.script D).K) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    let q4 := D.n
                    let q7 := GermKit.U.standard Type
                    let q9 := ParamV.j u q4 s i
                    have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
                    let q14 := q9 ^ (u.dim + 1)
                    let q28 := ProdObj (StationV u q4 s i) (ProbeV u q4 s)
                    have q32 := @ActDataV.nf u D
                    have q33 := @ActDataV.gal u D
                    have q34 := ParamV.instNeZeroNatLvl u i
                    have q38 := fun (q1 : ShelfModel.Stage) => have q6 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
                      (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q6 :); have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                      (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                      have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast
                      (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast
                      (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :);
                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q14) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :);
                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q9) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q17 (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :);
                      have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HPadV u.dim q9) _ (fun i_1 => Fin (upDy (Nat.cast
                      (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q8 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :);
                      have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (StationV u q4 s i) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
                      (q2 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :); have q24 := (Transfer.Prog.models_push _
                      (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :);
                      have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProbeV u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q28 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
                      (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q28 _
                      (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
                      (q2 i_1) * (s * ParamV.L u ^ 2))) :) q29 q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) _ _ q30 :); have q35 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Raw.LeafV u
                      (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
                      (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => Raw.Table.forward (F.table i) P a (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
                      (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u
                      (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (HMatrix q28 q28 (ActDataV.script D).K) _ q5 q31 :); (Transfer.doneBase q1 _ q35 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                    exact Transfer.doneClose _ _ q38))))

def term : D.script.R :=
  Ring.inverse (W.bend l S i) * W.raw F i P a * W.bend l S i

end

def ride (σ : D.script.Br) (P : u.Index → D.arena.Zone) (a : F.Paths) :
    D.script.R :=
  ((wheelV u).map (fun i => W.term F l S i (P i) (a i))).prod *
    Op.gate ((permV D l σ)⁻¹)

def hub : D.script.Bop :=
  fun σ => W.ride F l S σ (fun i => S.z i σ) F.quiet

end WorkshopV

variable {D : ActDataV u} {s : ℝ} {W : WorkshopV D s} {F : Raw.Factory D.arena}

lemma TriV.mul {X Y} (hx : TriV W X) (hy : TriV W Y) : TriV W (X * Y) := by
  intro x y g h
  obtain ⟨_,_,_,h₁,h₂⟩ := via h
  exact (hx _ _ _ h₁).trans (hy _ _ _ h₂)

lemma TriV.gate (g : Gate) : TriV W (Op.gate g) := by
  intro x y a h
  rw [Op.coeff_gate] at h
  split at h
  next he => rw [he.1]
  exact (h rfl).elim

namespace WorkshopV

variable (W F) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index) {P : D.arena.Zone}
  (a : F.Path i)

lemma both_apply (x : D.S) : W.both i x = ipair (W.station i x) (W.probe x) :=
  hpPair_apply ..

include W in
lemma late {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) : (Transfer.Prog.readProp ((_ : PUnit.{1}) × ℕ) (fun ρ => p (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
  (delta% D.toSpectator.2))) := by
  have h' := (u.j_sized D.large W.pos i).dyadic_atTop (h.mono (fun _ hj _ => hj))
  (suffices q0 : ∀ (capture : ℕ), p (upDy (Nat.cast capture * ParamV.jScale u s i)) → p (upDy (Nat.cast capture * ParamV.jScale u s i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 D.n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 D.n (ParamV.jScale u s i)) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.j u D.n s i) _ (fun i_1 => upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => p ρ.2) _ _ q6 :); have q14 := (fun (q8 : Reidx q1) (q9 : ∀ (i_1 : ShelfModel.Sample), p (upDy (Nat.cast (q2
        (q8.run i_1)) * ParamV.jScale u s i))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => p (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) _ _ q11 :); have q13 := (Transfer.finish _ _ q12 (fun (q10 : ShelfModel.Sample) => q0 _ (q9 q10)) :);
        (Transfer.doneBase q8.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ h' _ q7 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
      exact Transfer.doneClose _ _ q17); clear h'; intro capture h')
  exact h'

lemma raw_unit (hp : (F.table i).Site P) : IsUnit (W.raw F i P a) := by
  apply Op.inflate_isUnit
  rw [Op.isUnit_ofMatrix,isUnit_iff_exists]
  have hj := W.late i (F.table i).runs
  (suffices q0 : ∀ (capture : ℕ), Raw.Table.Running (F.table i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → ∃ b, Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2))) * b = 1 ∧ b * Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) = 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      have q7 := @ActDataV.nf u D
      have q8 := @ActDataV.gal u D
      let q9 := ParamV.lvl u i
      have q10 := ParamV.instNeZeroNatLvl u i
      let q12 := GermKit.U.standard Type
      let q13 := fixed (ParamV.Grid u q9)
      let q15 := ParamV.j u q4 s i
      have q16 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q15
      let q20 := q15 ^ (u.dim + 1)
      let q23 := HFin q20
      let q25 := HFin q15
      let q28 := HPadV u.dim q15
      let q31 := StationV u q4 s i
      let q34 := ParamV.k u q4 s
      let q37 := ProbeV u q4 s
      let q40 := ProdObj q31 q37
      let q45 := HMatrix q40 q40 (ActDataV.script D).K
      let q49 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      have q78 := fun (q50 : ShelfModel.Stage) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => ParamV.Grid u q9) (@Transfer.Prog.models_empty q50) (@Transfer.tr_std q50 Type (ParamV.Grid u q9)) :);
        have q76 := (fun (q51 : ShelfModel.Sample → ℕ) (q52 : Rep q50 q4 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q51 (@Transfer.Prog.models_empty q50) q52 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ q15 _ _ (@Transfer.Prog.models_empty q50) (@Transfer.Prog.rep_read q50 _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _
        (@Transfer.Prog.models_push q50 (PUnit.{1}) _ _ _ q4 _ q51 (@Transfer.Prog.models_empty q50) q52))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i_1 => upDy (Nat.cast
        (q51 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q50) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q50) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q51
        (@Transfer.Prog.models_empty q50) q52 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i_1 => upDy
        (Nat.cast (q51 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q50) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q25 _
        (fun i_1 => Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i))) q58 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _
        (fun i_1 => Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i)) :) q54 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i_1 => ParamV.Grid u q9 × Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i)) :)
        (@Transfer.Prog.models_empty q50) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => upDy (Nat.cast (q51 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q50)
        (@Transfer.Prog.rep_read q50 _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q59) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q37 _ (fun i => Fin (upDy (Nat.cast (q51 i) * (s * ParamV.L u ^ 2))) :) q67 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q40 _ (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q51 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q50) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q40 _ (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast
        (q51 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q51 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q51 i_1) * (s * ParamV.L u ^ 2))) :) q72 q71 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) _ _ q73 :); have q75 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Raw.LeafV u q9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u q9 (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => Raw.Table.forward (F.table i) P a (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Raw.LeafV u q9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u q9 (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ q45 _ q53 q74 :); (Transfer.doneBase q50 _ q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℕ) q76 :)
      have q79 := Transfer.doneClose _ _ q78
      let q80 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Raw.LeafV u q9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u q9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))
        (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Raw.Table.forward (F.table i) P a (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) q49 q45 q79
      have q100 := @instHIdxProdObj._proof_1 q31 q37 instHIdxProdObj (instHIdxHFin q34)
      have q101 := @instHIdxProdObj._proof_1 q13 q28 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q9)) instHIdxProdObj
      have q102 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q9) GridV.instFintype
      have q105 := @instHIdxProdObj._proof_1 q23 q25 (instHIdxHFin q20) (instHIdxHFin q15)
      have q117 := @HMatrix.instOneElOfZero._proof_1 q40 ((ActDataV.script D).K) instHIdxProdObj instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q118 := @instHIdxProdObj._proof_2 q31 q37 instHIdxProdObj (instHIdxHFin q34)
      have q119 := @instHIdxProdObj._proof_2 q13 q28 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q9)) instHIdxProdObj
      have q120 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (ParamV.Grid u q9) (fun a b => Subtype.instDecidableEq a b)
      have q123 := @instHIdxProdObj._proof_2 q23 q25 (instHIdxHFin q20) (instHIdxHFin q15)
      have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q143 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample), Raw.Table.Running (F.table i) (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i))) => have q11 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => ParamV.Grid u q9)
        (@Transfer.Prog.models_empty q5.stage) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i_1 => upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q5.stage) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i_1 => upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q22 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) q24 (@Transfer.Prog.rep_readType _ _ _ _ _ q19) :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q14 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i_1 => ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q5.stage) q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q17 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q5.stage) q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q37 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) :) q32 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q40 _ (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q5.stage) q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q40 _
        (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * (s * ParamV.L u ^ 2))) :) q41 q39 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) _ _ q42 :); have q139 := (fun (q44 : Obj.El q45) (q46 : Reidx q5.stage)
        (q47 : ((i_1 : ShelfModel.Sample) → Matrix ((ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i))) × Fin
        (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K :)) (q48 : Rep q46.stage q44 q47) => have q81 := (@HMatrix.mul._proof_1 q40 q40 q40
        ((ActDataV.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q80 q44 :); have q82 := (@Transfer.tr_std q46.stage Type (ParamV.Grid u q9) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q13 _ (fun i => ParamV.Grid u q9) (@Transfer.Prog.models_empty q46.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q46))) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q46.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q84) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q46.stage) q86 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i))) q87 (@Transfer.Prog.rep_readType _ _ _ _ _ q84) :);
        have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i)) :) q83 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i_1 => ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q46.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => upDy (Nat.cast (q2 (q5.run
        (q46.run i))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q46))) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q37 _
        (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q46.run i))) * (s * ParamV.L u ^ 2))) :) q92 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q40 _ (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q46.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q40 _ (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2
        (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2))) :) q97 q96 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q40 _ (fun i_1 => (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2))) :) q98 q96 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ q102 _ (@Transfer.Prog.models_empty q46.stage) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q13) _ idxFin _ (fun i => inferInstance) q90 q103 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q20) _ q85 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q23) _ idxFin _ (fun i_1 => inferInstance) q88 q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q15) _ q84 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q25) _ idxFin _ (fun i_1 => inferInstance) q107 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q28) _ idxFin _
        (fun i_1 => inferInstance) q104 (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q109) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q31) _ idxFin _ (fun i_1 => inferInstance) q95
        (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q110) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q34) _ q93 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q37) _ idxFin _
        (fun i => inferInstance) q111 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q40) _ idxFin _ (fun i_1 => inferInstance) q99 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q113) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q45 _ q80 _ (fun i_1 => Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * ParamV.jScale u s i)) (upDy
        (Nat.cast (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2))) :) q114 (@Transfer.Prog.rep_read _ _ _ _ q49 q45 q79 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q46.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q46))) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q45 _ q44 _ q47 q115 q48 :);
        have q121 := (Transfer.Prog.rep_read _ _ _ _ _ q120 _ (@Transfer.Prog.models_empty q46.stage) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q13) _ idxDec _ (fun i => inferInstance) q90 q121 :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q20) _ q85 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q23) _ idxDec _ (fun i_1 => inferInstance) q88 q124 :);
        have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q15) _ q84 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q25) _ idxDec _ (fun i_1 => inferInstance) q125 q126 :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q28) _ idxDec _ (fun i_1 => inferInstance) q122 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q127) :); have q129 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) (DecEqObj q31) _ idxDec _ (fun i_1 => inferInstance) q95 (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q128) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q34) _ q93 :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q37) _ idxDec _ (fun i => inferInstance) q129 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q40) _ idxDec _
        (fun i_1 => inferInstance) q97 (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q131) :); have q133 := (Transfer.tr_eq _ _ (q80 * q44) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q116) (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q132) :);
        have q134 := (@HMatrix.mul._proof_1 q40 q40 q40 ((ActDataV.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q44 q80 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (ActDataV.script D).K) q45 _ q44 _ q47 q114 q48 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
        (Rep.reidx q3 q5) q46) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q45 _ q80 _ (fun i_1 => Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2 (q5.run
        (q46.run i_1))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q46.run i_1))) * (s * ParamV.L u ^ 2))) :) q135 (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q136) :); have q138 := (Transfer.tr_eq _ _ (q44 * q80) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q134 _ q137) (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q132) :); (Transfer.tr_and _ _ _ _ q133 q138 :) :); have q140 := (Transfer.tr_ex q45 _ (fun b => q80 * b = 1 ∧ b * q80 = 1) (fun i_1 b =>
        Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2))) * b = 1 ∧ b * Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2))) = 1 :) q43 q139 :); have q142 := (Transfer.finish _ _ q140 (fun (q141 : ShelfModel.Sample) => q0 _ (q6 q141)) :);
        (Transfer.doneBase q5.stage _ q142 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q143 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q145 :)
      exact Transfer.doneClose _ _ q147); clear hj; intro capture hj)
  rw [← isUnit_iff_exists]
  exact hj.forward_unit hp a _

lemma raw_tri (hp : (F.table i).Site P) : TriV W (W.raw F i P a) := by
  intro x y g h
  unfold raw at h
  have he := plug_ne h
  rw [both_apply,both_apply] at he
  have hj := W.late i (F.table i).runs
  (suffices q0 : ∀ (capture : ℕ), Raw.Table.Running (F.table i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → ∀ (capture_1 : Type) (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i)))) (x : capture_1) (capture_3 : Port capture_1 (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))))
     (y : capture_1), ¬Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) (capture_2.get x, capture_3.get x)
     (capture_2.get y, capture_3.get y) = 0 → (capture_3.get x).val ≤ (capture_3.get y).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      have q7 := @ActDataV.nf u D
      have q8 := @ActDataV.gal u D
      have q9 := ParamV.instNeZeroNatLvl u i
      let q12 := GermKit.U.standard Type
      let q13 := D.S
      let q16 := fixed (ParamV.Grid u (ParamV.lvl u i))
      let q18 := ParamV.j u q4 s i
      have q19 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q18
      let q23 := q18 ^ (u.dim + 1)
      let q26 := HFin q23
      let q28 := HFin q18
      let q31 := HPadV u.dim q18
      let q34 := StationV u q4 s i
      let q40 := HP q13 q34
      let q47 := ParamV.k u q4 s
      let q50 := ProbeV u q4 s
      let q56 := HP q13 q50
      let q61 := ProdObj q34 q50
      let q62 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      let q63 := HMatrix q61 q61 (ActDataV.script D).K
      have q93 := fun (q64 : ShelfModel.Stage) => have q68 := (@Transfer.tr_std q64 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q16 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
        (@Transfer.Prog.models_empty q64) q68 :); have q91 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q64 q4 q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q65 (@Transfer.Prog.models_empty q64) q66 :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_push q64 (PUnit.{1}) _ _ _ q18 _ _ (@Transfer.Prog.models_empty q64) (@Transfer.Prog.rep_read q64 _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _
        (@Transfer.Prog.models_push q64 (PUnit.{1}) _ _ _ q4 _ q65 (@Transfer.Prog.models_empty q64) q66))) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast
        (q65 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q64) q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q64) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q65
        (@Transfer.Prog.models_empty q64) q66 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy
        (Nat.cast (q65 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q64) q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _
        (fun i_1 => Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i))) q73 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _
        (fun i_1 => Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i)) :) q69 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :);
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q34 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q65 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q64) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => upDy (Nat.cast (q65 i) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q64) (@Transfer.Prog.rep_read q64 _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q74) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q50 _ (fun i => Fin (upDy (Nat.cast (q65 i) * (s * ParamV.L u ^ 2))) :) q82 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q61 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q65 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q65 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q64) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q61 _ (fun i_1 => (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q65 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q65 i_1) * (s * ParamV.L u ^ 2))) :) q87 q86 :);
        have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) _ _ q88 :); have q90 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))
        (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ =>
        Raw.Table.forward (F.table i) P a (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ q63 _ q67 q89 :); (Transfer.doneBase q64 _ q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q91 :)
      have q94 := Transfer.doneClose _ _ q93
      let q95 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u (ParamV.lvl u i) (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Raw.Table.forward (F.table i) P a (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) q62 q63 q94
      let q96 := hpGet (station W i)
      let q97 := ieval q96 x
      let q98 := hpGet (probe W)
      let q99 := ieval q98 x
      let q100 := ipair q97 q99
      let q101 := ieval q96 y
      let q102 := ieval q98 y
      let q103 := ipair q101 q102
      have q104 := @HMatrix.entry._proof_1 q61 q61 ((ActDataV.script D).K) q95 q100 q103
      let q136 := Arr q13 q50
      have q193 := fun (q1 : ShelfModel.Stage) => have q191 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q189 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample), Raw.Table.Running (F.table i) (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i))) => have q15 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q16 _ (fun i_1 => ParamV.Grid u
        (ParamV.lvl u i)) (@Transfer.Prog.models_empty q5.stage) q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q5.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q22) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q25 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q17 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q187 := (fun
        (q10 : ShelfModel.Sample → Type) (q11 : Rep q5.stage q13 q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ q10 (@Transfer.Prog.models_empty q5.stage) q11 :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) q12 _ q34 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q14 q33 :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q35 :); have q186 := (fun (q37 : Reidx q5.stage) (q38 : ((i_1 : ShelfModel.Sample) → Port (q10 (q37.run i_1)) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
        (Nat.cast (q2 (q5.run (q37.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i_1))) * ParamV.jScale u s i))) :)) (q39 : Rep q37.stage (station W i) q38) => have q184 := (fun
        (q41 : Reidx q37.stage) (q42 : (i : ShelfModel.Sample) → q10 (q37.run (q41.run i))) (q43 : Rep q41.stage x q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => q10 (q37.run (q41.run i)))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q11 q37) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run (q37.run (q41.run i))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q37) q41) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q45 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run (q41.run i)))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q41.stage) q46 :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q50 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run
        (q41.run i)))) * (s * ParamV.L u ^ 2))) :) q44 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q51 :); have q183 := (fun (q53 : Reidx q41.stage) (q54 : ((i : ShelfModel.Sample) → Port (q10 (q37.run
        (q41.run (q53.run i)))) (Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run i))))) * (s * ParamV.L u ^ 2)))) :)) (q55 : Rep q53.stage (probe W) q54) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q37) q41) q53 :);
        have q182 := (fun (q58 : Reidx q53.stage) (q59 : (i : ShelfModel.Sample) → q10 (q37.run (q41.run (q53.run (q58.run i))))) (q60 : Rep q58.stage y q59) => have q105 := (@Transfer.tr_std q58.stage Type (ParamV.Grid u
        (ParamV.lvl u i)) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q16 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q58.stage) q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q37) q41) q53) q58)) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))
        (@Transfer.Prog.models_empty q58.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q58.stage) (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q108) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q58.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i))) q111 (@Transfer.Prog.rep_readType _ _ _ _ _ q108) :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q12 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i)) :) q106 q113 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q34 _ (fun i_1 =>
        ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q58.stage) q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q37) q41) q53) q58)) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q47 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i)))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q58.stage) q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q50 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i)))))) * (s * ParamV.L u ^ 2))) :) q116 q119 :);
        have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q61 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run
        (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
        (q41.run (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q58.stage) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q61 _ (fun i_1 => (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q122 q121 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ q94 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q37) q41) q53) q58)) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q63 _ q95 _ (fun i_1 => Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2))) :) q123 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _
        (fun i => q10 (q37.run (q41.run (q53.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q57 q58) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q34 _ (fun i_1 => ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i)) :) q126 q115 :); have q128 := (Rep.reidx (@Rep.reidx _ q40 _ _ _ (@Rep.reidx _ q40 _ _ q38 q39 q41) q53) q58 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q40 _
        (station W i) _ (fun i => q38 (q41.run (q53.run (q58.run i)))) q127 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q13 q34 (station W i)) _ q129 :); have q131 := (@Transfer.Prog.models_push q58.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q13 q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q13) q34) q96
        ((fun i_1 => ⟨⟨PUnit.unit, q10 (q37.run (q41.run (q53.run (q58.run i_1))))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q38 (q41.run (q53.run
        (q58.run i_1)))).get) q127 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ x _ (fun i => q42 (q53.run (q58.run i))) q131 (Rep.reidx (Rep.reidx q43 q53) q58) :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 q34 q96 x) _ q132 :); have q134 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q34 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q34) q50) q97 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
        (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run
        (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q38 (q41.run (q53.run (q58.run i_1)))).get (q42 (q53.run (q58.run i_1)))) q120 q133 :);
        have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q13 q50 (probe W)) _ (@Transfer.Prog.models_push _ _ _ q56 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q12 _ q50 _ _ q126 q119) (@Rep.reidx _ q56 _ _ q54 q55 q58)) :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q50 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i)))))) * (s * ParamV.L u ^ 2))) :) q126 q119 :);
        have q138 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q136 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q12 Transfer.Prog.empty q13) q50) q98 ((fun i => ⟨⟨PUnit.unit, q10 (q37.run (q41.run (q53.run (q58.run i))))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q54 (q58.run i)).get) q137 q135 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ x _
        (fun i => q42 (q53.run (q58.run i))) q138 (Rep.reidx (Rep.reidx q43 q53) q58) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 q50 q98 x) _ q139 :); have q141 := (@Transfer.Prog.models_push q58.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q50 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q34) q50) q97) q99 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (q38 (q41.run (q53.run (q58.run i_1)))).get (q42 (q53.run (q58.run i_1)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q54 (q58.run i)).get
        (q42 (q53.run (q58.run i)))) q134 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q34 q50 q97 q99) _ q141 :); have q143 := (@Transfer.Prog.models_push q58.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q63
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q61) q61) q95) q100 ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
        (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) (fun i_1 => ((q38 (q41.run (q53.run (q58.run i_1)))).get (q42 (q53.run
        (q58.run i_1))), (q54 (q58.run i_1)).get (q42 (q53.run (q58.run i_1))))) q125 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q13 _ y _ q59 q131 q60 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q13 q34 q96 y) _ q144 :); have q146 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q34) q50) q101 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q38 (q41.run (q53.run (q58.run i_1)))).get (q59 i_1)) q120 q145 :); have q147 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q13 _ y _ q59 q138 q60 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 q50 q98 y) _ q147 :); have q149 := (@Transfer.Prog.models_push q58.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q50 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q34) q50) q101) q102 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (q38 (q41.run (q53.run (q58.run i_1)))).get (q59 i_1)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q54 (q58.run i)).get
        (q59 i)) q146 q148 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q34 q50 q101 q102) _ q149 :); have q151 := (@Transfer.Prog.models_push q58.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q61 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)
        (fun ρ => ρ.1.1.2) q61 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q61) q61) q95) q100) q103 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
        (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2
        (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run i_1)))))) * (s * ParamV.L u ^ 2)))⟩, ((q38 (q41.run (q53.run (q58.run i_1)))).get (q42
        (q53.run (q58.run i_1))), (q54 (q58.run i_1)).get (q42 (q53.run (q58.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i_1 => ((q38
        (q41.run (q53.run (q58.run i_1)))).get (q59 i_1), (q54 (q58.run i_1)).get (q59 i_1))) q143 q150 :); have q152 := (@Transfer.tr_std q58.stage ((ActDataV.script D).K) 0 :); have q153 := (Transfer.tr_eq _ _
        (HMatrix.entry q95 q100 q103) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q151) q152 :); have q180 := (fun (q154 : Reidx q58.stage) (q155 : (∀ (i_1 : ShelfModel.Sample), ¬Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2
        (q5.run (q37.run (q41.run (q53.run (q58.run (q154.run i_1))))))) * ParamV.jScale u s i)) (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run (q154.run i_1))))))) * (s * ParamV.L u ^ 2))) ((q38 (q41.run (q53.run (q58.run
        (q154.run i_1))))).get (q42 (q53.run (q58.run (q154.run i_1)))), (q54 (q58.run (q154.run i_1))).get (q42 (q53.run (q58.run (q154.run i_1))))) ((q38 (q41.run (q53.run (q58.run (q154.run i_1))))).get (q59 (q154.run i_1)), (q54
        (q58.run (q154.run i_1))).get (q59 (q154.run i_1))) = 0 :)) => have q156 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run (q37.run (q41.run (q53.run (q58.run (q154.run i)))))))
        (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q37) q41) q53) q58) q154) :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run
        (q154.run i))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q154.stage) q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => q10 (q37.run (q41.run (q53.run (q58.run
        (q154.run i)))))) (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ q12 _ _ _ (Rep.reidx q57 q58) q154) :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q158 :); have q161 := (Transfer.Prog.models_push _
        (fun ρ => Type) q12 _ q50 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run (q154.run i))))))) * (s * ParamV.L u ^ 2))) :) q159 q160 :); have q162 := (Rep.reidx
        (@Rep.reidx _ q56 _ _ q54 q55 q58) q154 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q56 _ (probe W) _ (fun i => q54 (q58.run (q154.run i))) q161 q162 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q13 q50 (probe W)) _ q163 :); have q165 := (@Transfer.Prog.models_push q154.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q136 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty q13) q50) q98 ((fun i => ⟨⟨PUnit.unit, q10 (q37.run (q41.run (q53.run (q58.run (q154.run i)))))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run
        (q58.run (q154.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q54 (q58.run (q154.run i))).get) q161 q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q13 _ x _ (fun i => q42 (q53.run (q58.run (q154.run i)))) q165 (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q43 q53) q58) q154) :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 q50 q98 x) _ q166 :);
        have q168 := (@Transfer.Prog.models_push q154.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q47) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q47) q99 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2
        (q5.run (q37.run (q41.run (q53.run (q58.run (q154.run i))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q54 (q58.run (q154.run i))).get (q42 (q53.run (q58.run (q154.run i))))) q158 q167 :);
        have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q47 q99) _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q99) _ (fun i => ((q54 (q58.run (q154.run i))).get (q42 (q53.run (q58.run
        (q154.run i))))).val) (@Transfer.Prog.models_empty q154.stage) q169 :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q13 q50 q98 y) _ (@Transfer.Prog.models_push _ _ _ q13 _ y _ _ q165
        (@Rep.reidx _ _ _ y q59 q60 q154)) :); have q172 := (@Transfer.Prog.models_push q154.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q47) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q47) q102
        ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q5.run (q37.run (q41.run (q53.run (q58.run (q154.run i))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q54 (q58.run (q154.run i))).get (q59
        (q154.run i))) q158 q171 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q47 q102) _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q102) _ (fun i => ((q54 (q58.run
        (q154.run i))).get (q59 (q154.run i))).val) q170 q173 :); have q175 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q174 :); have q178 := (fun (q176 : ShelfModel.Sample) => have q177 := (q6 (q37.run (q41.run (q53.run
        (q58.run (q154.run q176))))) :); (q0 _ q177 _ _ _ _ _ (q155 q176) :) :); (Transfer.doneBase q154.stage _ (Transfer.finish _ _ q175 q178) :) :); (Transfer.dischargeProof _ _ _ he _ (Transfer.tr_not _ _ q153) q180 :) :);
        (Transfer.discharge _ _ _ _ _ q57 q182 :) :); (Transfer.discharge _ _ q56 _ _ q52 q183 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q11 q37) q184 :) :); (Transfer.discharge _ _ q40 _ _ q36 q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q187 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q189 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q191 :)
      exact Transfer.doneClose _ _ q193); clear x y h he hj; intro capture hj capture capture x capture y he)
  exact hj.forward_tri hp a _ _ _ he

def hubFrame (W : WorkshopV D s) (i : u.Index) : Arch.FrameV D (u.lvl i) where
  point := Arch.FrameV.readPoint (W.station i)
  raw := 1

lemma bend_eq : W.bend l S i = (W.hubFrame i).bend (S.gatesV l i) :=
  (W.hubFrame i).inflate_twist _ _ rfl

lemma bend_unit : IsUnit (W.bend l S i) := by
  rw [bend_eq]
  exact Arch.FrameV.bend_unit ..

lemma bend_good : (W.bend l S i).Good D.n := by
  rw [bend_eq]
  exact Arch.FrameV.bend_good ..

lemma bend_inv_good : (Ring.inverse (W.bend l S i)).Good D.n := by
  rw [bend_eq,Arch.FrameV.bend_inverse]
  exact Arch.FrameV.bend_good ..

lemma bend_inv : Ring.inverse (W.bend l S i) =
    Op.inflate (W.station i) (twistV u _ _ (S.gatesV l i)⁻¹) := by
  rw [bend_eq,Arch.FrameV.bend_inverse,(W.hubFrame i).inflate_twist _ _ rfl]

lemma station_tri (X : Op _ D.K Gate) : TriV W (Op.inflate (W.station i) X) :=
  fun _ _ _ h => by rw [Op.diag_inflate (W.orth_probe i).symm h]

lemma bend_tri : TriV W (W.bend l S i) :=
  W.station_tri _ _

lemma bend_inv_tri : TriV W (Ring.inverse (W.bend l S i)) := by
  rw [bend_inv]
  exact W.station_tri _ _

lemma term_tri (hp : (F.table i).Site P) : TriV W (W.term F l S i P a) :=
  ((W.bend_inv_tri l S i).mul (W.raw_tri _ _ _ hp)).mul (W.bend_tri l S i)

end WorkshopV
end Jets
end OAI.NumberTheory.ShaFiniteness
