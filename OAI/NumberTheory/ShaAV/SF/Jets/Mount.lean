-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Wheel
public import OAI.NumberTheory.ShaAV.SF.Jets.LocalPaths
public import OAI.NumberTheory.ShaFiniteness.Jets.Mount

/- Modified from ShaFiniteness.Jets.Mount; see also credits in ShaFiniteness. -/

/-!
# Plugging scalar matrices into a workshop
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable {q : Nat.Primes}

namespace WorkshopV
open EC

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

lemma probe_both (X) :
    mount D.script W.probe X =
      mount D.script (W.both i) (hpInflate hpSnd X) := by
  rw [mount_apply, mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport,
    both, hpPair_snd]

lemma probe_bend (X) :
    Commute (mount D.script W.probe X) (W.bend l S i) := by
  rw [mount_apply, bend]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

lemma probe_bend_inv (X) :
    Commute (mount D.script W.probe X) (Ring.inverse (W.bend l S i)) := by
  rw [mount_apply, bend_inv]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

abbrev WheelIdx (D : ActDataV u) (s : ℝ) (i : u.Index) :=
  StationV u D.n s i ×ᵢ ProbeV u D.n s

def rawMat (P : D.arena.Zone) (a : F.Path i) :
    HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Raw.LeafV u (ParamV.lvl u i) (upDy
    (Nat.cast (delta% ρ.2) * ParamV.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Raw.Table.forward (F.table i) P a (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i)) (upDy (Nat.cast
    (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (WheelIdx D s i) (WheelIdx D s i) ↥D.K) (by
      (set_option backward.isDefEq.respectTransparency false in
       let qq4 := D.n
       let qq7 := GermKit.U.standard Type
       let qq9 := ParamV.j u qq4 s i
       have qq10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) qq9
       let qq14 := qq9 ^ (u.dim + 1)
       let qq28 := WheelIdx D s i
       have qq32 := @ActDataV.nf u D
       have qq33 := @ActDataV.gal u D
       have qq34 := ParamV.instNeZeroNatLvl u i
       have qq38 := fun (qq1 : ShelfModel.Stage) => have qq6 := (@Transfer.tr_std qq1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
         (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty qq1) qq6 :); have qq36 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ D.n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _
         (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq9 _ (fun i_1 => upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq1) qq12 :);
         have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq14 _ (fun i_1 => upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty qq1)
         (Transfer.Prog.rep_read _ _ _ _ _ qq10 _ qq13) :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (HFin qq14) _ (fun i_1 => Fin (upDy
         (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty qq1) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (HFin qq9) _ (fun i_1 => Fin (upDy (Nat.cast
         (qq2 i_1) * ParamV.jScale u s i))) qq17 (@Transfer.Prog.rep_readType qq1 _ _ _ _ qq13) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq18 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) qq7 _ (HPadV u.dim qq9) _ (fun i_1 => Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i)) :) qq8 qq19 :); have qq21 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 × ρ.2) _ _ qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (StationV u qq4 s i) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
         (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty qq1) qq21 :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4
         (s * ParamV.L u ^ 2 :)) _ qq11 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u qq4 s) _ (fun i => upDy (Nat.cast (qq2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty qq1) qq23 :);
         have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ (ProbeV u qq4 s) _ (fun i => Fin (upDy (Nat.cast
         (qq2 i) * (s * ParamV.L u ^ 2))) :) qq22 qq25 :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq26 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq28 _ (fun i_1 => (ParamV.Grid u
         (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2))) :)
         (@Transfer.Prog.models_empty qq1) qq27 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq7 _ qq28 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
         (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2))) :) qq29 qq27 :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq30 :); have qq35 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u
         (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => Raw.Table.forward (F.table i) P a (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
         (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (HMatrix qq28 qq28 ↥D.K) _ qq5 qq31 :);
         (Transfer.doneBase qq1 _ qq35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq36 :)
       exact Transfer.doneClose _ _ qq38))

lemma raw_mount (P a) :
    W.raw F i P a = mount D.script (W.both i) (rawMat F i P a) := rfl

lemma bend_robust (v : FinEmb D.K q) : Robust v (W.bend l S i) :=
  ⟨W.bend_unit .., (W.bend_good ..).local v, (W.bend_inv_good ..).local v⟩

variable {i} {v : FinEmb D.K q} {P : D.arena.Zone} {a : F.Path i}

lemma raw_robust (hp : (F.table i).Site P) (h : (F.table i).LocalPath v P a) :
    Robust v (W.raw F i P a) := by
  rw [raw_mount]
  apply mount_robust
  have hj := W.late i ((F.table i).runs.and h)
  (suffices qqq0 : ∀ (capture : ℕ), (Raw.Table.Running (F.table i) (upDy (Nat.cast capture * ParamV.jScale u s i)) ∧ ∀ (k : ℕ), LocalBoth v (Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) k)) → IsUnit
     (Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ∧ LocalBoth v (Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy
     (Nat.cast capture * (s * ParamV.L u ^ 2)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := D.n
      have qq7 := @ActDataV.nf u D
      have qq8 := @ActDataV.gal u D
      let qq9 := ParamV.lvl u i
      have qq10 := ParamV.instNeZeroNatLvl u i
      let qq12 := GermKit.U.standard Type
      let qq13 := fixed (ParamV.Grid u qq9)
      let qq15 := ParamV.j u qq4 s i
      have qq16 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) qq15
      let qq20 := qq15 ^ (u.dim + 1)
      let qq23 := HFin qq20
      let qq25 := HFin qq15
      let qq28 := HPadV u.dim qq15
      let qq31 := StationV u qq4 s i
      let qq34 := ParamV.k u qq4 s
      let qq37 := ProbeV u qq4 s
      let qq40 := ProdObj qq31 qq37
      have qq42 := @instHIdxProdObj._proof_1 qq31 qq37 instHIdxProdObj (instHIdxHFin qq34)
      have qq43 := @instHIdxProdObj._proof_1 qq13 qq28 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u qq9)) instHIdxProdObj
      have qq44 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u qq9) GridV.instFintype
      have qq47 := @instHIdxProdObj._proof_1 qq23 qq25 (instHIdxHFin qq20) (instHIdxHFin qq15)
      have qq57 := @instHIdxProdObj._proof_2 qq31 qq37 instHIdxProdObj (instHIdxHFin qq34)
      have qq58 := @instHIdxProdObj._proof_2 qq13 qq28 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u qq9)) instHIdxProdObj
      have qq59 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (ParamV.Grid u qq9) (fun a b => Subtype.instDecidableEq a b)
      have qq62 := @instHIdxProdObj._proof_2 qq23 qq25 (instHIdxHFin qq20) (instHIdxHFin qq15)
      let qq94 := WheelIdx D s i
      have qq101 := fun (qq72 : ShelfModel.Stage) => have qq76 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq13 _ (fun i => ParamV.Grid u qq9) (@Transfer.Prog.models_empty qq72) (@Transfer.tr_std qq72 Type
        (ParamV.Grid u qq9)) :); have qq99 := (fun (qq73 : ShelfModel.Sample → ℕ) (qq74 : Rep qq72 qq4 qq73) => have qq75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq73 (@Transfer.Prog.models_empty qq72) qq74 :);
        have qq77 := (Transfer.Prog.rep_read _ _ _ _ _ qq16 _ (@Transfer.Prog.models_push qq72 (PUnit.{1}) _ _ _ qq15 _ _ (@Transfer.Prog.models_empty qq72) (@Transfer.Prog.rep_read qq72 _ _ _ _ _ (dyLen._proof_1 qq4
        (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push qq72 (PUnit.{1}) _ _ _ qq4 _ qq73 (@Transfer.Prog.models_empty qq72) qq74))) :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq20 _ (fun i_1 => upDy
        (Nat.cast (qq73 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty qq72) qq77 :); have qq79 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq12 _ qq23 _ (fun i_1 => Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty qq72) qq79 :); have qq81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq73
        (@Transfer.Prog.models_empty qq72) qq74 :); have qq82 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ qq81 :); have qq83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq15 _ (fun i_1 =>
        upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq72) qq82 :); have qq84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq83 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq12 _ qq25 _ (fun i_1 => Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i))) qq80 qq84 :); have qq86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq85 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq12 _ qq28 _ (fun i_1 => Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i)) :) qq76 qq86 :); have qq88 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq31 _ (fun i_1 => ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (qq73 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty qq72) qq88 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq34 _ (fun i => upDy (Nat.cast (qq73 i) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty qq72) (@Transfer.Prog.rep_read qq72 _ _ _ _ _ (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2 :)) _ qq81) :); have qq91 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq90 :);
        have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq37 _ (fun i => Fin (upDy (Nat.cast (qq73 i) * (s * ParamV.L u ^ 2))) :) qq89 qq91 :); have qq93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq92 :);
        have qq95 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq94 _ (fun i_1 => (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (qq73 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq73 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty qq72) qq93 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq94 _ (fun i_1 =>
        (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq73 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq73 i_1) * (s * ParamV.L u ^ 2))) :) qq95 qq93 :);
        have qq97 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq96 :); have qq98 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Raw.LeafV u qq9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u qq9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => Raw.Table.forward (F.table i) P a
        (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Raw.LeafV u qq9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Raw.LeafV u qq9 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (HMatrix qq94 qq94 ↥D.K) _ qq75 qq97 :);
        (Transfer.doneBase qq72 _ qq98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq72 Type ℕ) qq99 :)
      have qq113 := fun (qq1 : ShelfModel.Stage) => have qq111 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq109 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i_1 : ShelfModel.Sample), Raw.Table.Running (F.table i) (upDy
        (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) ∧ ∀ (k : ℕ), LocalBoth v (Raw.Table.forward (F.table i) P a (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) k)) => have qq11 := (@Transfer.tr_std qq5.stage Type
        (ParamV.Grid u qq9) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq13 _ (fun i => ParamV.Grid u qq9) (@Transfer.Prog.models_empty qq5.stage) qq11 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq4 _ (fun i => qq2 (qq5.run i)) (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ qq17 :);
        have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq15 _ (fun i_1 => upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq5.stage) qq18 :);
        have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq20 _ (fun i_1 => upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty qq5.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ qq16 _ qq19) :); have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq21 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq23 _ (fun i_1 => Fin (upDy (Nat.cast
        (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty qq5.stage) qq22 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq25 _ (fun i_1 => Fin (upDy (Nat.cast (qq2
        (qq5.run i_1)) * ParamV.jScale u s i))) qq24 (@Transfer.Prog.rep_readType _ _ _ _ _ qq19) :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq26 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq12 _ qq28 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) :) qq14 qq27 :);
        have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq29 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq31 _ (fun i_1 => ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2
        (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty qq5.stage) qq30 :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2 :)) _ qq17 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq34 _ (fun i => upDy (Nat.cast (qq2 (qq5.run i)) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty qq5.stage) qq33 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq35 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq37 _ (fun i => Fin (upDy (Nat.cast (qq2
        (qq5.run i)) * (s * ParamV.L u ^ 2))) :) qq32 qq36 :); have qq39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq38 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq12 _ qq40 _ (fun i_1 =>
        (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2
        (qq5.run i_1)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty qq5.stage) qq39 :); have qq45 := (Transfer.Prog.rep_read _ _ _ _ _ qq44 _ (@Transfer.Prog.models_empty qq5.stage) :); have qq46 := (Transfer.Prog.models_push _
        (fun ρ => Fintype ρ.1.2) (FintObj qq13) _ idxFin _ (fun i => inferInstance) qq29 qq45 :); have qq48 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 qq20) _ qq21 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj qq23) _ idxFin _ (fun i_1 => inferInstance) qq26 qq48 :); have qq50 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 qq15) _ qq19 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj qq25) _ idxFin _ (fun i_1 => inferInstance) qq49 qq50 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq28) _ idxFin _ (fun i_1 => inferInstance) qq46
        (Transfer.Prog.rep_read _ _ _ _ _ qq47 _ qq51) :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq31) _ idxFin _ (fun i_1 => inferInstance) qq38 (Transfer.Prog.rep_read _ _ _ _ _ qq43 _ qq52) :);
        have qq54 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 qq34) _ qq35 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq37) _ idxFin _ (fun i => inferInstance) qq53 qq54 :);
        have qq56 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj qq40) _ idxFin _ (fun i_1 => inferInstance) qq41 (Transfer.Prog.rep_read _ _ _ _ _ qq42 _ qq55) :); have qq60 := (Transfer.Prog.rep_read _ _ _ _ _ qq59 _
        (@Transfer.Prog.models_empty qq5.stage) :); have qq61 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq13) _ idxDec _ (fun i => inferInstance) qq29 qq60 :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _
        (instHIdxHFin._proof_2 qq20) _ qq21 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq23) _ idxDec _ (fun i_1 => inferInstance) qq26 qq63 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _
        (instHIdxHFin._proof_2 qq15) _ qq19 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq25) _ idxDec _ (fun i_1 => inferInstance) qq64 qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) (DecEqObj qq28) _ idxDec _ (fun i_1 => inferInstance) qq61 (Transfer.Prog.rep_read _ _ _ _ _ qq62 _ qq66) :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq31) _ idxDec _
        (fun i_1 => inferInstance) qq38 (Transfer.Prog.rep_read _ _ _ _ _ qq58 _ qq67) :); have qq69 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 qq34) _ qq35 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.1.2) (DecEqObj qq37) _ idxDec _ (fun i => inferInstance) qq68 qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq40) _ idxDec _ (fun i_1 => inferInstance) qq56
        (Transfer.Prog.rep_read _ _ _ _ _ qq57 _ qq70) :); have qq102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => qq2 (qq5.run i)) (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :);
        have qq103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq101) _ qq102 :); have qq104 := (@Transfer.Prog.models_push qq5.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 (ActDataV.script D).K) (HMatrix qq40 qq40 (ActDataV.script D).K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => DecidableEq ρ.1.2) (DecEqObj qq40) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj qq40) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq12 Transfer.Prog.empty qq40) idxFin) idxDec) (rawMat F i P a) ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u qq9 × Fin (upDy
        (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2
        (qq5.run i_1)) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2)) :) (fun i_1 => Raw.Table.forward (F.table i) P a (upDy (Nat.cast
        (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) (upDy (Nat.cast (qq2 (qq5.run i_1)) * (s * ParamV.L u ^ 2))) :) qq71 qq103 :); have qq105 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 (ActDataV.script D).K) => @And (@IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 (ActDataV.script D).K) (@Semiring.toMonoid
        (Matrix ρ.1.1.1.2 ρ.1.1.1.2 (ActDataV.script D).K) (@Matrix.semiring ρ.1.1.1.2 ((ActDataV.script D).K) _ ρ.1.1.2 ρ.1.2)) ρ.2) (@LocalBoth q ((ActDataV.script D).K) _ ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 v ρ.2)) _ _ qq104 :); have qq107 := (fun
        (qq106 : ShelfModel.Sample) => qqq0 _ (qq6 qq106) :); (Transfer.doneBase qq5.stage _ (Transfer.finish _ _ qq105 qq107) :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
        (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq111 :)
      exact Transfer.doneClose _ _ qq113); clear hj; intro capture hj)
  exact ⟨hj.1.forward_unit hp a _, hj.2 _⟩

lemma term_robust (hp : (F.table i).Site P) (h : (F.table i).LocalPath v P a) :
    Robust v (W.term F l S i P a) :=
  ((W.bend_robust l S i v).inverse.mul (W.raw_robust F hp h)).mul (W.bend_robust ..)

lemma ride_at (σ) (P : u.Index → D.arena.Zone) (a : F.Paths)
    (hp : ∀ i, (F.table i).Site (P i)) (h : ∀ i, (F.table i).LocalPath v (P i) (a i)) :
    At v (W.ride F l S σ P a) := by
  suffices Robust v (W.ride F l S σ P a) from this.2
  unfold ride
  induction wheelV u with
  | nil => simpa using robust_gate D.script v ((permV D l σ)⁻¹)
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (W.term_robust F l S (hp i) (h i)).mul ih

lemma center_at (σ) (P : u.Index → D.arena.Zone) (hp : ∀ i, (F.table i).Site (P i))
    (v : FinEmb D.K D.arena.p) :
    At v (W.ride F l S σ P F.quiet) :=
  W.ride_at F l S σ P _ hp (fun i => (F.table i).local_still (hp i) v)

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
