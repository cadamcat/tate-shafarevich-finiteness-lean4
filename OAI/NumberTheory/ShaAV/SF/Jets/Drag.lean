-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Extras

/- Modified from ShaFiniteness.Jets.Finish; see also credits in ShaFiniteness. -/

/-!
## Torsion endpoint at the distinguished station

The product of drags is the twisted torsion transfer product with
a compensating gate shift. At the distinguished station we pay a
torsion test (between two pure spectator operators) for
the drag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

namespace WorkshopV

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

def drag (i : u.Index) (t : u.Γ) : D.script.R :=
  W.term F l S i (F.tor i t) (F.quiet i) * Op.gate (l.shift (fun m => -(S.β i m • t)))

lemma shift_term (i P a f) : Commute (Op.gate (l.shift f)) (W.term F l S i P a) :=
  let h := W.shift_bend l S i f
  ((inverseR h).mul_right ((W.raw_pure ..).commute _).symm).mul_right h

private lemma shift_sum (f : u.Index → M → u.Γ) :
    (Op.gate (l.shift (fun m => -(∑ i, f i m))) : D.script.R) =
      run (wheelV u) (fun i => Op.gate (l.shift (fun m => -(f i m)))) := by
  have h : (wheelV u).toFinset = Finset.univ := by ext i; cases i <;> simp [wheelV]
  rw [← h]
  clear h
  have nd := wheel_ndV u
  generalize wheelV u = L at nd ⊢
  induction L with
  | nil => simp; change Op.gate (l.shift 0) = _; simp
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons,run_cons,← ih nd.2, ← Op.gate_mul, ← l.shift_add]
    refine congrArg (Op.gate ∘ l.shift) (funext fun m => ?_)
    rw [Finset.sum_insert (by simpa using nd.1),neg_add]; rfl

lemma final_drag (σ) (t : u.Index → u.Γ) :
    W.ride F l S σ (fun i => F.tor i (t i)) F.quiet *
      Op.gate (permV D l σ) *
      Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) =
        run (wheelV u) (fun i => W.drag F l S i (t i)) := by
  unfold ride drag
  rw [mul_assoc _ (Op.gate ((permV D l σ)⁻¹)), ← Op.gate_mul, inv_mul_cancel, Op.gate_one, mul_one,
    shift_sum (f := fun i m => S.β i m • t i),run_mul (wheel_ndV u)]
  · rfl
  exact fun _ _ _ => W.shift_term ..

private abbrev FOp (D : ActDataV u) (s : ℝ) :=
  HMatrix (StationV u D.n s none) (StationV u D.n s none) D.K

private def FM (c : ℝ) (B : FOp D s) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none)))
    (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) ↥D.K) (fun ρ => Raw.Scaling (Nat.cast (upDy (Nat.cast
    (delta% (delta% ρ.1).2) * ParamV.jScale u s none)) * c) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
    (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) ↥D.K) (FOp D s) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) B)

set_option maxHeartbeats 4000000 in
private lemma fm_side {c B} (hb : FM (D := D) (s := s) c B) :
    Plain D.n W.pool (mount D.script (W.station none) B) ∧
      W.turn l S none (mount D.script (W.station none) B) =
        mount D.script (W.station none) B := by
  have hc : ((u.j D.n s none : ℝˢ) * std c) ≼ (D.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q3 : (Hy ℝ) := hnatCast (ParamV.j u D.n s none)
                                                                let q4 := q3 * std c
                                                                let q5 : (Hy ℝ) := hnatCast D.n
                                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                let q9 := Tropic.Step.two q8
                                                                have q13 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => Tropic.Step.one q8)
                                                                  (Tropic.fork q8 3 (fun h => q3) fun h => std c)) }) 2 (Tropic.Step.one q8) 11 rfl rfl
                                                                have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
                                                                have q21 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => Tropic.Step.one q8)
                                                                  (Tropic.fork q8 3 (fun h => q3) fun h => std c)) }) 0 q5 11 rfl rfl
                                                                have q22 := Tropic.spot_intro q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => Tropic.Step.one q8)
                                                                  (Tropic.fork q8 3 (fun h => q3) fun h => std c)) }) 1 q4 11 rfl rfl
                                                                have q23 := Tropic.checked q8 ({ base := 11, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q4) (Tropic.fork q8 2 (fun h => Tropic.Step.one q8)
                                                                  (Tropic.fork q8 3 (fun h => q3) fun h => std c)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 11 4))))))) 11 rfl rfl
                                                                have q25 := fun (q1 : ¬Grow 2 q4 q5) => have q11 := (fun (q6 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_z q8 q9 q4 q5 q1 (Tropic.Step.prod_left q8 q3
                                                                  (std c) q4 rfl q6) :); have q12 := (Tropic.Step.cmp_link q8 q9 q3 q5 (@Sized.bdd _ _ _ (@js u D s W _)) q11 :); have q15 := (Tropic.Mag.plus _ _ _ _
                                                                  (Tropic.Mag.ofUnit _ _ q9 _ q14) _ (@Tropic.Mag.ofUnit q8 _ q9 _ (@Tropic.Mag.ofMul q8 _ q3 _ (@Tropic.spot_intro q8 _ 3 q3 11 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q8 _ 4 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 1 q4 11 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q9 q4 q5 q1))) :); have q18 := (fun
                                                                  (q16 : Tropic.Good q8 false false (std c)) => Tropic.Step.cmp_z q8 q9 q4 q5 q1 (Tropic.Step.prod_right q8 q3 (std c) q4 rfl q16) :); have q19 := (Tropic.Mag.weak _ _ _ q9 _ _
                                                                  (@Tropic.spot_intro q8 _ 4 _ 11 rfl rfl) _ _ q13 (@And.left _ _ (@trop_std c)) q18 (Tropic.Mag.rootMark q8 q9) :); have q20 := (Tropic.Mag.plus _ _ _ _
                                                                  (@Tropic.Mag.weak q8 _ q9 q9 q3 _ (@Tropic.spot_intro q8 _ 3 q3 11 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 0 q5 11 rfl rfl) (@Sized.bdd _ _ _ (@js u D s W _)) q11
                                                                  (@Tropic.Mag.rootMark q8 q9)) _ q19 :); have q24 := (Tropic.Mag.forceOut _ _ _ q9 _ _ q21 _ _ q22 q1 q12 _ (Tropic.Mag.plus _ _ _ _ q15 _ q20) q23 :);
                                                                  (Tropic.Mag.finish _ _ q24 :)
                                                                exact byContradiction q25)
  have hp : Plain D.n (W.station none) (mount D.script (W.station none) B) := by
    refine mount_plain ?_ ?_ hc
    · (suffices q0 : ∀ (capture : ℕ), ∀ {x13 : Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (ParamV.Grid u
                                           (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) ↥D.K}, (@Raw.Scaling D.K (ParamV.Grid u
         (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (@instFintypeProd (ParamV.Grid u (ParamV.lvl u none)) (Fin (upDy
         (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (@GridV.instFintype u.dim (ParamV.lvl u none) FM._proof_1) _) _ (Nat.cast (upDy
         (Nat.cast capture * ParamV.jScale u s none)) * c) x13) → Tag x13 (Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s none)) * c) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q6 := GermKit.U.standard Type
          let q8 := ParamV.j u q4 s none
          have q9 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q8
          let q13 := q8 ^ (u.dim + 1)
          let q16 := HFin q13
          let q18 := HFin q8
          let q21 := HPadV u.dim q8
          let q24 := StationV u q4 s none
          have q31 := ParamV.instNeZeroNatLvl u none
          let q49 : (Hy ℝ) := hnatCast q8
          let q54 := q49 * std c
          have q63 := fun (q1 : ShelfModel.Stage) => have q5 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u none)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u (ParamV.lvl u none))) _
            (fun i => ParamV.Grid u (ParamV.lvl u none)) (@Transfer.Prog.models_empty q1) q5 :); have q61 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => upDy
            (Nat.cast (q2 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
            have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q15 :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) q17 (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :); have q20 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none)) :) q7 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => ParamV.Grid u
            (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q23 :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none)) :) q25 q23 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q26 :); have q60 := (fun (q28 : Reidx q1) (q29 : ((i : ShelfModel.Sample) → Matrix (ParamV.Grid u
            (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q28.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q28.run i)) * ParamV.jScale u s none))) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2
            (q28.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q28.run i)) * ParamV.jScale u s none))) ↥D.K :)) (q30 : Rep q28.stage B q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ D.n _ (fun i => q2 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q3 q28) :); have q33 := (Transfer.Prog.models_push _ ((fun ρ => Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) (FOp D s) _ B _ q29 q32 q30 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Raw.Scaling (Nat.cast (upDy
            (Nat.cast ρ.1.2 * ParamV.jScale u s none)) * c) ρ.2) _ _ q33 :); have q59 := (fun (q35 : Reidx q28.stage) (q36 : ∀ (i : ShelfModel.Sample), Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q28.run
            (q35.run i))) * ParamV.jScale u s none)) * c) (q29 (q35.run i))) => have q37 := (@Transfer.tr_std q35.stage Type (ParamV.Grid u (ParamV.lvl u none)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed
            (ParamV.Grid u (ParamV.lvl u none))) _ (fun i => ParamV.Grid u (ParamV.lvl u none)) (@Transfer.Prog.models_empty q35.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => upDy (Nat.cast
            (q2 (q28.run (q35.run i))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q28) q35))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q28.run
            (q35.run i))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q35.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q39) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :);
            have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run (q35.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q35.stage) q41 :);
            have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q18 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run (q35.run i))) * ParamV.jScale u s none))) q42 (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :);
            have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 (q28.run
            (q35.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q28.run (q35.run i))) * ParamV.jScale u s none)) :) q38 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :);
            have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q28.run (q35.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
            (q28.run (q35.run i))) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q35.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) (HMatrix q24 q24 ↥D.K) _ B _ (fun i => q29
            (q35.run i)) q47 (@Rep.reidx _ _ _ B q29 q30 q35) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q39 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q49 _
            (fun i => Nat.cast (upDy (Nat.cast (q2 (q28.run (q35.run i))) * ParamV.jScale u s none))) (@Transfer.Prog.models_empty q35.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i =>
            c) q51 (@Transfer.tr_std q35.stage ℝ c) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q49 (std c)) _ q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q54 _
            (fun i => Nat.cast (upDy (Nat.cast (q2 (q28.run (q35.run i))) * ParamV.jScale u s none)) * c) q48 q53 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q55 :); have q58 := (Transfer.finish
            (HTag B q54) _ q56 (fun (q57 : ShelfModel.Sample) => q0 _ (q36 q57)) :); (Transfer.doneBase q35.stage _ q58 :) :); (Transfer.dischargeProof _ _ _ hb _ q34 q59 :) :); (Transfer.discharge _ _ (FOp D s) _ _ q27 q60 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :)
          exact Transfer.doneClose _ _ q63); clear B hb; intro capture B hb); exact hb.tag
    · (suffices q0 : ∀ (capture : ℕ) {B : Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (ParamV.Grid u
                                        (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) ↥D.K}, Raw.Scaling (Nat.cast (upDy
         (Nat.cast capture * ParamV.jScale u s none)) * c) B → IsUnit B from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := ParamV.lvl u none
          let q6 := GermKit.U.standard Type
          let q7 := fixed (ParamV.Grid u q5)
          let q9 := ParamV.j u q4 s none
          have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
          let q14 := q9 ^ (u.dim + 1)
          let q17 := HFin q14
          let q19 := HFin q9
          let q22 := HPadV u.dim q9
          let q25 := StationV u q4 s none
          have q32 := ParamV.instNeZeroNatLvl u none
          have q49 := @instHIdxProdObj._proof_1 q7 q22 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q5)) instHIdxProdObj
          have q50 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q5) GridV.instFintype
          have q53 := @instHIdxProdObj._proof_1 q17 q19 (instHIdxHFin q14) (instHIdxHFin q9)
          have q60 := @instHIdxProdObj._proof_2 q7 q22 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q5)) instHIdxProdObj
          have q61 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (ParamV.Grid u q5) (fun a b => Subtype.instDecidableEq a b)
          have q64 := @instHIdxProdObj._proof_2 q17 q19 (instHIdxHFin q14) (instHIdxHFin q9)
          have q79 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u q5)) :);
            have q77 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
            (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q1) q12 :);
            have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :);
            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
            (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) q18 (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :);
            have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
            (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i =>
            ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.models_push _
            (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q26 q24 :);
            have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q27 :); have q76 := (fun (q29 : Reidx q1) (q30 : ((i : ShelfModel.Sample) → Matrix (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
            (q29.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run i)) * ParamV.jScale u s none))) (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
            (upDy (Nat.cast (q2 (q29.run i)) * ParamV.jScale u s none))) ↥D.K :)) (q31 : Rep q29.stage B q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q29.run i))
            (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q3 q29) :); have q34 := (Transfer.Prog.models_push _ ((fun ρ => Matrix (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s none))) (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :)
            (FOp D s) _ B _ q30 q33 q31 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Raw.Scaling (Nat.cast (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s none)) * c) ρ.2) _ _ q34 :); have q75 := (fun (q36 : Reidx q29.stage)
            (q37 : ∀ (i : ShelfModel.Sample), Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none)) * c) (q30 (q36.run i))) => have q38 := (@Transfer.tr_std q36.stage Type (ParamV.Grid u q5) :);
            have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q36.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy
            (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q29) q36))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q29.run
            (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q36.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q40) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :);
            have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q36.stage) q42 :);
            have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none))) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :);
            have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run
            (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none)) :) q39 q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :);
            have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run
            (q36.run i))) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q36.stage) q47 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ q50 _ (@Transfer.Prog.models_empty q36.stage) :); have q52 := (Transfer.Prog.models_push _
            (fun ρ => Fintype ρ.1.2) (FintObj q7) _ idxFin _ (fun i => inferInstance) q46 q51 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q14) _ q41 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
            Fintype ρ.1.2) (FintObj q17) _ idxFin _ (fun i => inferInstance) q44 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q9) _ q40 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
            (FintObj q19) _ idxFin _ (fun i => inferInstance) q55 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q22) _ idxFin _ (fun i => inferInstance) q52
            (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q57) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q25) _ idxFin _ (fun i => inferInstance) q48 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q58) :);
            have q62 := (Transfer.Prog.rep_read _ _ _ _ _ q61 _ (@Transfer.Prog.models_empty q36.stage) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q7) _ idxDec _ (fun i => inferInstance) q46 q62 :);
            have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q14) _ q41 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q17) _ idxDec _ (fun i => inferInstance) q44 q65 :);
            have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q9) _ q40 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q19) _ idxDec _ (fun i => inferInstance) q66 q67 :);
            have q69 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q22) _ idxDec _ (fun i => inferInstance) q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q68) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
            DecidableEq ρ.1.2) (DecEqObj q25) _ idxDec _ (fun i => inferInstance) q59 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K)
            (HMatrix q25 q25 ↥D.K) _ B _ (fun i => q30 (q36.run i)) q70 (@Rep.reidx _ _ _ B q30 q31 q36) :); have q72 := (Transfer.Prog.tr_readProp _ (fun
            (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) => @IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Semiring.toMonoid (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K)
            (@Matrix.semiring ρ.1.1.1.2 ↥D.K _ ρ.1.1.2 ρ.1.2)) ρ.2) _ _ q71 :); have q74 := (Transfer.finish _ _ q72 (fun (q73 : ShelfModel.Sample) => q0 _ (q37 q73)) :); (Transfer.doneBase q36.stage _ q74 :) :);
            (Transfer.dischargeProof _ _ _ hb _ q35 q75 :) :); (Transfer.discharge _ _ (FOp D s) _ _ q28 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
          exact Transfer.doneClose _ _ q79); clear B hb; intro capture B hb); exact hb.unit
  refine ⟨⟨hp.onPort.larger,hp.pure,hp.rat,hp.unit⟩,
    W.turn_fixed l S none mount_pure (fun _ _ _ h => ?_)⟩
  rw [mount_coeff h] at h
  (suffices q0 : ∀ (capture : ℕ), ∀ {x19 : Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (ParamV.Grid u
                                       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) ↥D.K}, (@Raw.Scaling D.K (ParamV.Grid u
     (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (@instFintypeProd (ParamV.Grid u (ParamV.lvl u none)) (Fin (upDy
     (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (@GridV.instFintype u.dim (ParamV.lvl u none) FM._proof_1) _) _ (Nat.cast (upDy
     (Nat.cast capture * ParamV.jScale u s none)) * c) x19) → ∀ (x21 : Type), ∀ (x22 : Port x21 (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s none)))), ∀ (x23 : x21), ∀ (x24 : x21), (@Not (@Eq ((ActDataV.script D).K) (x19 (x22.get x23) (x22.get x24)) 0)) → (x22.get x23).1 = (x22.get x24).1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      let q4 := D.n
      let q5 := ParamV.lvl u none
      let q6 := GermKit.U.standard Type
      let q7 := fixed (ParamV.Grid u q5)
      let q9 := ParamV.j u q4 s none
      have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
      let q14 := q9 ^ (u.dim + 1)
      let q17 := HFin q14
      let q19 := HFin q9
      let q22 := HPadV u.dim q9
      let q25 := StationV u q4 s none
      have q32 := ParamV.instNeZeroNatLvl u none
      let q40 := D.S
      let q57 := HP q40 q25
      let q58 := station W none
      let q62 := (ActDataV.script D).S
      let q66 := hpGet q58
      let q67 := ieval q66 qi1
      let q68 := ieval q66 qi2
      have q69 := @HMatrix.entry._proof_1 q25 q25 ((ActDataV.script D).K) B q67 q68
      have q100 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q101 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q100)
      have q102 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q101
      have q103 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q102
      let q108 := hpGet q58
      let q109 := ieval q108 qi1
      let q127 := ProdObj q7 q22
      let q130 := ieval q108 qi2
      have q152 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u q5)) :);
        have q150 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q1) q12 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) q18 (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i =>
        ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q26 q24 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q27 :); have q149 := (fun (q29 : Reidx q1) (q30 : ((i : ShelfModel.Sample) → Matrix (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
        (q29.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run i)) * ParamV.jScale u s none))) (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q29.run i)) * ParamV.jScale u s none))) ↥D.K :)) (q31 : Rep q29.stage B q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q29.run i)) (@Transfer.Prog.models_empty q29.stage)
        (Rep.reidx q3 q29) :); have q34 := (Transfer.Prog.models_push _ ((fun ρ => Matrix (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none)))
        (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) (FOp D s) _ B _ q30 q33 q31 :);
        have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => Raw.Scaling (Nat.cast (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s none)) * c) ρ.2) _ _ q34 :); have q148 := (fun (q36 : Reidx q29.stage) (q37 : ∀ (i : ShelfModel.Sample), Raw.Scaling
        (Nat.cast (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none)) * c) (q30 (q36.run i))) => have q42 := (@Transfer.tr_std q36.stage Type (ParamV.Grid u q5) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q36.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q29.run
        (q36.run i))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q29) q36))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q29.run
        (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q36.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q44) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q36.stage) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none))) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ q44) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run
        (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none)) :) q43 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :);
        have q146 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q36.stage q40 q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q40 _ q38 (@Transfer.Prog.models_empty q36.stage) q39 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run
        (q36.run i))) * ParamV.jScale u s none)) :) q41 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q52 :); have q145 := (fun (q54 : Reidx q36.stage) (q55 : ((i : ShelfModel.Sample) → Port (q38
        (q54.run i)) (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run i)))) * ParamV.jScale u s none))) :))
        (q56 : Rep q54.stage q58 q55) => have q143 := (fun (q59 : Reidx q54.stage) (q60 : (i : ShelfModel.Sample) → q38 (q54.run (q59.run i))) (q61 : Rep q59.stage qi1 q60) => have q72 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q29) q36) q54) q59 :); have q141 := (fun (q63 : Reidx q59.stage) (q64 : (i : ShelfModel.Sample) → q38 (q54.run (q59.run (q63.run i)))) (q65 : Rep q63.stage qi2 q64) => have q70 := (@Transfer.tr_std q63.stage Type
        (ParamV.Grid u q5) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q63.stage) q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4 _ (fun i => q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q72 q63) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
        (ParamV.jScale u s none)) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none))
        (@Transfer.Prog.models_empty q63.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q63.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q75) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q63.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none))) q78 (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none)) :) q71 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i =>
        ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q63.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run
        (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none)) :) q83 q82 :); have q85 := (Rep.reidx
        (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q30 q31 q36) q54) q59) q63 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q25 q25 (ActDataV.script D).K) _ B _
        (fun i => q30 (q36.run (q54.run (q59.run (q63.run i))))) q84 q85 :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q54) q59) q63 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q62 _ (fun i => q38 (q54.run
        (q59.run (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none)) :) q88 q82 :); have q90 := (Rep.reidx
        (@Rep.reidx _ q57 _ q58 q55 q56 q59) q63 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q62 q25) _ q58 _ (fun i => q55 (q59.run (q63.run i))) q89 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q62 q25 q58) _ q91 :); have q93 := (@Transfer.Prog.models_push q63.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q62 q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q62) q25) q66 ((fun i => ⟨⟨PUnit.unit, q38 (q54.run (q59.run (q63.run i)))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :)
        (fun i => (q55 (q59.run (q63.run i))).get) q89 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q62 _ qi1 _ (fun i => q60 (q63.run i)) q93 (Rep.reidx q61 q63) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q62 q25 q66 qi1) _ q94 :); have q96 := (@Transfer.Prog.models_push q63.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q25 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q25 q25 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q25) q25) B) q67 ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none))⟩, q30 (q36.run (q54.run (q59.run (q63.run i))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
        (ActDataV.script D).K)) :) (fun i => (q55 (q59.run (q63.run i))).get (q60 (q63.run i))) q86 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q62 _ qi2 _ q64 q93 q65 :);
        have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q62 q25 q66 qi2) _ q97 :); have q99 := (@Transfer.Prog.models_push q63.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
        (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q25 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q25 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q25 q25 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q25) q25) B) q67) q68 ((fun i => ⟨⟨⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run i)))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run i)))))) * ParamV.jScale u s none))⟩, q30 (q36.run (q54.run (q59.run (q63.run i))))⟩, (q55 (q59.run
        (q63.run i))).get (q60 (q63.run i))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i => (q55 (q59.run (q63.run i))).get (q64 i)) q96 q98 :);
        have q104 := (@Transfer.tr_std q63.stage ((ActDataV.script D).K) 0 :); have q105 := (Transfer.tr_eq _ _ (HMatrix.entry B q67 q68) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q99) q104 :); have q139 := (fun (q106 : Reidx q63.stage)
        (q107 : ∀ (i : ShelfModel.Sample), ¬q30 (q36.run (q54.run (q59.run (q63.run (q106.run i))))) ((q55 (q59.run (q63.run (q106.run i)))).get (q60 (q63.run (q106.run i)))) ((q55 (q59.run (q63.run (q106.run i)))).get (q64
        (q106.run i))) = 0) => have q110 := (@Transfer.tr_std q106.stage Type (ParamV.Grid u q5) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5)
        (@Transfer.Prog.models_empty q106.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run
        (q106.run i))))))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q106.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q72 q63) q106))) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q106.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q112) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q106.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run
        (q106.run i))))))) * ParamV.jScale u s none))) q115 (@Transfer.Prog.rep_readType _ _ _ _ _ q112) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run
        (q106.run i))))))) * ParamV.jScale u s none)) :) q111 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q40 _ (fun i => q38 (q54.run (q59.run (q63.run (q106.run i))))) (@Transfer.Prog.models_empty q106.stage)
        (Rep.reidx q87 q106) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
        (q29.run (q36.run (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run
        (q106.run i))))))) * ParamV.jScale u s none)) :) q119 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q55 (q59.run (q63.run (q106.run i)))) q121 (Rep.reidx q90 q106) :);
        have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q40 q25 q58) _ q122 :); have q124 := (@Transfer.Prog.models_push q106.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q40 q25)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q40) q25) q108 ((fun i => ⟨⟨PUnit.unit, q38 (q54.run (q59.run (q63.run
        (q106.run i))))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run
        (q63.run (q106.run i))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q55 (q59.run (q63.run (q106.run i)))).get) q121 q123 :); have q125 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q40 _ qi1 _ (fun i => q60 (q63.run (q106.run i))) q124 (Rep.reidx (Rep.reidx q61 q63) q106) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q40 q25 q108 qi1) _ q125 :);
        have q128 := (@Transfer.Prog.models_push q106.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q127 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q7) q22) q109 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q5⟩, Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q55 (q59.run (q63.run (q106.run i)))).get (q60
        (q63.run (q106.run i)))) q118 q126 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q22 q109) _ q128 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q40 q25 q108 qi2) _
        (@Transfer.Prog.models_push _ _ _ q40 _ qi2 _ _ q124 (@Rep.reidx _ q62 _ qi2 q64 q65 q106)) :); have q132 := (@Transfer.Prog.models_push q106.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q127
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q22) q130 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q5⟩, Fin (upDy (Nat.cast (q2 (q29.run (q36.run
        (q54.run (q59.run (q63.run (q106.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q36.run (q54.run (q59.run (q63.run
        (q106.run i))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q55 (q59.run (q63.run (q106.run i)))).get (q64 (q106.run i))) q118 q131 :);
        have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q22 q130) _ q132 :); have q134 := (Transfer.tr_eq _ _ (ifst q109) (ifst q130) _ _ q129 q133 :); have q137 := (fun (q135 : ShelfModel.Sample) => have q136 := (q37
        (q54.run (q59.run (q63.run (q106.run q135)))) :); (q0 _ q136 _ _ _ _ (q107 q135) :) :); (Transfer.doneBase q106.stage _ (Transfer.finish _ _ q134 q137) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q105) q139 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q39 q54) q59) q141 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q39 q54) q143 :) :); (Transfer.discharge _ _ q57 _ _ q53 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q36.stage (Type 1) Type) q146 :) :); (Transfer.dischargeProof _ _ _ hb _ q35 q148 :) :); (Transfer.discharge _ _ (FOp D s) _ _ q28 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q150 :)
      exact Transfer.doneClose _ _ q152); rename_i qc2 qc1 _; clear B hb hp qc2 qc1 h; intro capture B hb capture capture _ _ h)
  exact congrArg Prod.fst (by_contra fun ne => h (hb.diag ne))

private def FMat (t : u.Γ) : FOp D s :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u none) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) (CoordV u (ParamV.lvl u none) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) ↥D.K)
    (fun ρ => J.tor (ParamV.lvl u none) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (FOp D s) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q8 := ParamV.j u q4 s none
       have q9 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q8
       let q13 := q8 ^ (u.dim + 1)
       let q21 := StationV u q4 s none
       have q25 := @ActDataV.nf u D
       have q26 := @ActDataV.gal u D
       have q30 := fun (q1 : ShelfModel.Stage) => have q6 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u none)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u
         (ParamV.lvl u none))) _ (fun i => ParamV.Grid u (ParamV.lvl u none)) (@Transfer.Prog.models_empty q1) q6 :); have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
         (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q1) q11 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :);
         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q13) _ (fun i => Fin (upDy (Nat.cast
         (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q8) _ (fun i => Fin (upDy (Nat.cast
         (q2 i) * ParamV.jScale u s none))) q16 (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (HPadV u.dim q8) _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q7 q18 :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
         (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ q21 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q22 q20 :);
         have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q23 :); have q27 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u none) (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s none))) (CoordV u (ParamV.lvl u none) (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K) (fun ρ => J.tor (ParamV.lvl u none) (upDy (Nat.cast ρ.2 * ParamV.jScale u s none)) t)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (FOp D s) (fun i => ⟨PUnit.unit, q2 i⟩) q5 q24 :); (Transfer.doneBase q1 _ q27 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
       exact Transfer.doneClose _ _ q30))

set_option maxHeartbeats 4000000 in
lemma drag_distinguished (t : u.Γ) :
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      W.drag F l S none t = P * (Op.gate (l.shift (fun m => -(S.β none m • t))) *
        W.testF F.arch l (S.β none) t) * Q := by
  obtain ⟨c,h⟩ := (F.calibrated none).tor (Arch.fek_fitsV u W.pos).1
  obtain ⟨L,R,hL,hR,h⟩ :
      ∃ L R : FOp D s, FM c L ∧ FM c R ∧
        shaft F none (F.tor none t) = L * FMat F.arch t * R := by
    have hj := W.late none h
    (suffices q0 : ∀ (capture : ℕ), (∀ (t : ParamV.Γ u), ∃ L R, Raw.Scaling (Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s none)) * c) L ∧ Raw.Scaling (Nat.cast (upDy
       (Nat.cast capture * ParamV.jScale u s none)) * c) R ∧ Raw.Table.stem (F.table none) ((F.table none).tor t) (upDy (Nat.cast capture * ParamV.jScale u s none)) = L * F.arch.tor (ParamV.lvl u none) (upDy
       (Nat.cast capture * ParamV.jScale u s none)) t * R) → ∃ L R, Raw.Scaling (Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s none)) * c) L ∧ Raw.Scaling (Nat.cast (upDy
       (Nat.cast capture * ParamV.jScale u s none)) * c) R ∧ Raw.Table.stem (F.table none) (Raw.Factory.tor F none t) (upDy (Nat.cast capture * ParamV.jScale u s none)) = L * F.arch.tor (ParamV.lvl u none) (upDy
       (Nat.cast capture * ParamV.jScale u s none)) t * R from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := ParamV.lvl u none
        have q8 := ParamV.instNeZeroNatLvl u none
        have q9 := @ActDataV.nf u D
        have q10 := @ActDataV.gal u D
        let q12 := GermKit.U.standard Type
        let q13 := fixed (ParamV.Grid u q7)
        let q15 := ParamV.j u q4 s none
        have q16 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q15
        let q20 := q15 ^ (u.dim + 1)
        let q23 := HFin q20
        let q25 := HFin q15
        let q28 := HPadV u.dim q15
        let q31 := StationV u q4 s none
        let q36 := FOp D s
        have q60 := @shaft._proof_1 u D s F none (Raw.Factory.tor F none t)
        have q78 := @instHIdxProdObj._proof_1 q13 q28 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q7)) instHIdxProdObj
        have q79 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q7) GridV.instFintype
        have q82 := @instHIdxProdObj._proof_1 q23 q25 (instHIdxHFin q20) (instHIdxHFin q15)
        have q113 := fun (q90 : ShelfModel.Stage) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => ParamV.Grid u q7) (@Transfer.Prog.models_empty q90) (@Transfer.tr_std q90 Type (ParamV.Grid u q7)) :);
          have q111 := (fun (q91 : ShelfModel.Sample → ℕ) (q92 : Rep q90 q4 q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q91 (@Transfer.Prog.models_empty q90) q92 :);
          have q95 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push q90 (PUnit.{1}) _ _ _ q15 _ _ (@Transfer.Prog.models_empty q90) (@Transfer.Prog.rep_read q90 _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _
          (@Transfer.Prog.models_push q90 (PUnit.{1}) _ _ _ q4 _ q91 (@Transfer.Prog.models_empty q90) q92))) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => upDy (Nat.cast
          (q91 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q90) q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q12 _ q23 _ (fun i => Fin (upDy (Nat.cast (q91 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q90) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q91
          (@Transfer.Prog.models_empty q90) q92 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i =>
          upDy (Nat.cast (q91 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q90) q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q12 _ q25 _ (fun i => Fin (upDy (Nat.cast (q91 i) * ParamV.jScale u s none))) q98 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q12 _ q28 _ (fun i => Fin (upDy (Nat.cast (q91 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q91 i) * ParamV.jScale u s none)) :) q94 q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q91 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q91 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q90) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast
          (q91 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q91 i) * ParamV.jScale u s none)) :) q107 q106 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q108 :);
          have q110 := (@Transfer.Prog.fits q90 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u q7 (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) (CoordV u q7 (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K) (fun ρ => F.arch.tor q7
          (upDy (Nat.cast ρ.2 * ParamV.jScale u s none)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q36 (fun i => ⟨PUnit.unit, q91 i⟩) q93 q109 :); (Transfer.doneBase q90 _ q110 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q90 Type ℕ) q111 :)
        let q115 := HMatrix q31 q31 ↥D.K
        have q132 := fun (q1 : ShelfModel.Stage) => have q130 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q128 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample) (t : ParamV.Γ u), ∃ L R, Raw.Scaling (Nat.cast (upDy
          (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) * c) L ∧ Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) * c) R ∧ Raw.Table.stem (F.table none) ((F.table none).tor t) (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s none)) = L * F.arch.tor q7 (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) t * R) => have q11 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u q7) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => ParamV.Grid u q7) (@Transfer.Prog.models_empty q5.stage) q11 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
          (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q5.stage) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => upDy (Nat.cast
          (q2 (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q22 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q25 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none))) q24 (@Transfer.Prog.rep_readType _ _ _ _ _ q19) :);
          have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i => Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) :) q14 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q5.stage) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) :) q32 q30 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q33 :);
          have q124 : (∀ (q35 : Obj.El q36) (q37 : Reidx q5.stage) (q38 : (i : ShelfModel.Sample) → Matrix (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
            (q5.run (q37.run i))) * ParamV.jScale u s none))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
            (q37.run i))) * ParamV.jScale u s none))) ↥D.K), Rep q37.stage q35 q38 → Transfer.Tr q37.stage (∃ x, FM c q35 ∧ FM c x ∧ shaft F none (Raw.Factory.tor F none t) = q35 * FMat F.arch t * x) fun i => ∃ y, Raw.Scaling (Nat.cast
            (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) * c) (q38 i) ∧ Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) * c) y ∧ Raw.Table.stem (F.table none)
            (Raw.Factory.tor F none t) (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) = q38 i * F.arch.tor q7 (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) t * y :) := (fun (q35 : Obj.El q36)
          (q37 : Reidx q5.stage) (q38 : ((i : ShelfModel.Sample) → Matrix (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run i))) * ParamV.jScale u s none))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run i))) * ParamV.jScale u s none))) ↥D.K :)) (q39 : Rep q37.stage q35 q38) => have q40 := (@Transfer.tr_std q37.stage Type (ParamV.Grid u q7) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i =>
          ParamV.Grid u q7) (@Transfer.Prog.models_empty q37.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none))
          (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q37.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q37))) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1) :)
          (@Transfer.Prog.models_empty q37.stage) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q42) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q23 _
          (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q37.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q25 _ (fun i => Fin
          (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none))) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run i))) * ParamV.jScale u s none)) :) q41 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i =>
          ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) :)
          (@Transfer.Prog.models_empty q37.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) :) q50 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q51 :); let q61 := (q35 * FMat F.arch t :); have q89 := (@HMatrix.mul._proof_1 q31 q31 q31 ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q35 (FMat F.arch t) :); have q122 := (fun
          (q53 : Obj.El q36) (q54 : Reidx q37.stage) (q55 : ((i : ShelfModel.Sample) → Matrix (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
          (q54.run i)))) * ParamV.jScale u s none))) ↥D.K :)) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run (q37.run (q54.run i))))
          (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q37) q54) :); have q58 := (Transfer.Prog.models_push _ ((fun ρ => Matrix (ParamV.Grid u q7 × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) q36 _ q35 _ (fun i => q38 (q54.run i)) q57 (@Rep.reidx _ q36 _ q35 q38 q39 q54) :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => Raw.Scaling
          (Nat.cast (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s none)) * c) ρ.2) _ _ q58 :); have q62 := (@HMatrix.mul._proof_1 q31 q31 q31 ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q61 q53 :);
          have q63 := (@Transfer.tr_std q54.stage Type (ParamV.Grid u q7) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q13 _ (fun i => ParamV.Grid u q7) (@Transfer.Prog.models_empty q54.stage) q63 :);
          have q65 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q15 _ _ (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4
          (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q37) q54)))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q20 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q54.stage) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q54.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none))
          (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q54.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q37) q54))) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q25 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run (q54.run i)))) * ParamV.jScale u s none))) q68 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q28 _ (fun i => Fin (upDy
          (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none)) :) q64 q72 :); have q74 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
          (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q54.stage) q74 :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run (q54.run i)))) * ParamV.jScale u s none)) :) q75 q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q31 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
          (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none)) :) q76 q74 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ q79 _
          (@Transfer.Prog.models_empty q54.stage) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q13) _ idxFin _ (fun i => inferInstance) q73 q80 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 q20) _ q66 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q23) _ idxFin _ (fun i => inferInstance) q71 q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 q15) _ q69 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q25) _ idxFin _ (fun i => inferInstance) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
          Fintype ρ.1.2) (FintObj q28) _ idxFin _ (fun i => inferInstance) q81 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q31) _ idxFin _ (fun i =>
          inferInstance) q77 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q87) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ q57 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q115 _ q35 _ (fun i => q38 (q54.run i)) q88 (@Rep.reidx _ q36 _ q35 q38 q39 q54) :); have q117 := (@Transfer.Prog.models_push q54.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q115 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q115 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q31)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q12 Transfer.Prog.empty q31) q31) q31) idxFin) q35) (FMat F.arch t) ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none))⟩, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q37.run (q54.run i)))) * ParamV.jScale u s none))⟩, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
          (q54.run i)))) * ParamV.jScale u s none))⟩, inferInstance⟩, q38 (q54.run i)⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K)) :) (fun i =>
          F.arch.tor q7 (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none)) t) q116 q114 :); have q118 := (@Transfer.Prog.models_push q54.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q115 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q31)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q12 Transfer.Prog.empty q31) q31) q31) idxFin) q61 ((fun i => ⟨⟨⟨⟨PUnit.unit, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none))⟩, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
          (q54.run i)))) * ParamV.jScale u s none))⟩, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q37.run (q54.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q37.run
          (q54.run i)))) * ParamV.jScale u s none))⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)) :) (fun i => q38 (q54.run i) * F.arch.tor q7 (upDy (Nat.cast (q2 (q5.run
          (q37.run (q54.run i)))) * ParamV.jScale u s none)) t) q88 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q117) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q115 _ q53 _ q55 q118 q56 :);
          have q120 := (Transfer.tr_eq _ _ (shaft F none (Raw.Factory.tor F none t)) (q61 * q53) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q57) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q119) :); have q121 := (Transfer.tr_and
          (FM c q53) _ _ _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q36 _ q53 _ q55 q57 q56)) q120 :); (Transfer.tr_and (FM c q35) _ _ _ q59 q121 :) :); (Transfer.tr_ex q36 _ (fun R =>
          FM c q35 ∧ FM c R ∧ shaft F none (Raw.Factory.tor F none t) = q61 * R) (fun i R => Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) * c) (q38 i) ∧ Raw.Scaling (Nat.cast (upDy (Nat.cast (q2
          (q5.run (q37.run i))) * ParamV.jScale u s none)) * c) R ∧ Raw.Table.stem (F.table none) (Raw.Factory.tor F none t) (upDy (Nat.cast (q2 (q5.run (q37.run i))) * ParamV.jScale u s none)) = q38 i * F.arch.tor q7 (upDy (Nat.cast (q2
          (q5.run (q37.run i))) * ParamV.jScale u s none)) t * R) q52 q122 :) :); have q125 := (@Transfer.tr_ex ((q5.stage : ShelfModel.Stage) :) ((q36 : Obj) :) (((fun i => Matrix (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none))) ↥D.K :) : (ShelfModel.Sample → Type)) :) (((fun L => ∃ R, FM c L ∧ FM c R ∧ shaft F none (Raw.Factory.tor F none t) = L * FMat F.arch t * R) : (Obj.El q36 → Prop)) :)
          (((fun i L => ∃ R, Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) * c) L ∧ Raw.Scaling (Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) * c) R ∧ Raw.Table.stem (F.table none)
          (Raw.Factory.tor F none t) (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) = L * F.arch.tor q7 (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none)) t * R) : ((i : ShelfModel.Sample) → Matrix
          (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s none))) ↥D.K → Prop :)) :) q34 q124 :); have q127 := (Transfer.finish _ _ q125 (fun (q126 : ShelfModel.Sample) => q0 _
          (q6 q126)) :); (Transfer.doneBase q5.stage _ q127 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
          (@Transfer.Prog.models_empty q1) q3)) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q130 :)
        exact Transfer.doneClose _ _ q132); clear hj; intro capture hj)
    exact hj t
  obtain ⟨sl,tl⟩ := fm_side W l S hL
  obtain ⟨sr,tr⟩ := fm_side W l S hR
  refine ⟨_,_,sl,sr,?_⟩
  rw [drag, ← (W.shift_term ..).eq,(sl.pure.commute _).left_comm, mul_assoc]
  congr 1
  rw [← tl, ← tr, ← W.turn_testF _ l S t, ← turn_raw, ← map_mul, ← map_mul]
  rw [show (W.frameF F.arch t).raw =
    mount D.script (W.station none) (FMat F.arch t) by
      rw [mount_apply]; change Op.inflate _ (ArchKitV.torOp ..) = _
      refine congrArg (Op.inflate _) ?_
      (suffices q0 : ∀ (capture : ℕ), @Eq (Matrix (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (ParamV.Grid u
         (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (MonoidAlgebra (↥D.K) Gate)) (@Matrix.map (ParamV.Grid u (ParamV.lvl u none) × Fin
         (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
         (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) ↥D.K (MonoidAlgebra (↥D.K) Gate) (F.arch.tor (ParamV.lvl u none) (upDy
         (Nat.cast capture * ParamV.jScale u s none)) t) (@MonoidAlgebra.single ↥D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (@Matrix.map (ParamV.Grid u
         (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
         (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) ((ActDataV.script D).K) (@MonoidAlgebra ((ActDataV.script D).K) Gate (@DivisionSemiring.toSemiring
         ((ActDataV.script D).K) (@Semifield.toDivisionSemiring ((ActDataV.script D).K) (@Field.toSemifield ((ActDataV.script D).K) ((ActDataV.script D).field))))) (F.arch.tor (ParamV.lvl u none) (upDy
         (Nat.cast capture * ParamV.jScale u s none)) t) (@MonoidAlgebra.single ((ActDataV.script D).K) Gate (@DivisionSemiring.toSemiring ((ActDataV.script D).K) (@Semifield.toDivisionSemiring ((ActDataV.script D).K) (@Field.toSemifield
         ((ActDataV.script D).K) ((ActDataV.script D).field)))) (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := ParamV.lvl u none
          let q6 := ParamV.j u q4 s none
          let q7 := HCoordV u q5 q6
          have q8 := @ActDataV.nf u D
          have q9 := @ActDataV.gal u D
          let q10 := HMatrix q7 q7 ↥D.K
          have q11 := @ArchKitV.torOp._proof_1 u _ q8 q9 D.arena F.arch q5 q6 t
          let q12 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u q5 ρ.2) (CoordV u q5 ρ.2) ↥D.K) (fun ρ => F.arch.tor q5 ρ.2 t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q6) q10 q11
          have q13 := @Op.ofMatrix._proof_1 q7 ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup q12
          let q14 := GermKit.U.standard Type
          have q16 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q6
          let q20 := q6 ^ (u.dim + 1)
          let q23 := HFin q20
          let q25 := HFin q6
          let q28 := HPadV u.dim q6
          let q33 := StationV u q4 s none
          have q34 := @Op.ofMatrix._proof_1 q33 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup (FMat F.arch t)
          have q58 := fun (q35 : ShelfModel.Stage) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed (ParamV.Grid u q5)) _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q35) (@Transfer.tr_std q35 Type
            (ParamV.Grid u q5)) :); have q56 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q35 q4 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q36 (@Transfer.Prog.models_empty q35) q37 :);
            have q40 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q35) (@Transfer.Prog.rep_read q35 _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _
            (@Transfer.Prog.models_push q35 (PUnit.{1}) _ _ _ q4 _ q36 (@Transfer.Prog.models_empty q35) q37))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => upDy (Nat.cast
            (q36 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q35) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q14 _ q23 _ (fun i => Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q35) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q36
            (@Transfer.Prog.models_empty q35) q37 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => upDy
            (Nat.cast (q36 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q35) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q25 _
            (fun i => Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none))) q43 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _
            (fun i => Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none)) :) q39 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :);
            have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none)) :)
            (@Transfer.Prog.models_empty q35) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q36 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast (q36 i) * ParamV.jScale u s none)) :) q52 q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q53 :); have q55 := (@Transfer.Prog.fits q35 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix
            (CoordV u q5 (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) (CoordV u q5 (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) ↥D.K) (fun ρ => F.arch.tor q5 (upDy (Nat.cast ρ.2 * ParamV.jScale u s none)) t)
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (FOp D s) (fun i => ⟨PUnit.unit, q36 i⟩) q38 q54 :); (Transfer.doneBase q35 _ q55 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q56 :)
          have q68 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed (ParamV.Grid u q5)) _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
            (ParamV.Grid u q5)) :); have q66 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q1) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :)
            (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q19) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q23 _
            (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q25 _ (fun i => Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none))) q24 (@Transfer.Prog.rep_readType q1 _ _ _ _ q19) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q14 _ q28 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q15 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q7 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) q10 _ q12 _ (fun i => F.arch.tor q5 (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none)) t) q31 (@Transfer.Prog.rep_read q1 _ _ _ _ q10 q11 _ q19) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q30 :); have q62 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ =>
            Matrix ρ.2 ρ.2 (ActDataV.script D).K) (HMatrix q33 q33 (ActDataV.script D).K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q33) (FMat F.arch t) ((fun i => ⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy
            (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (fun i => F.arch.tor q5 (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s none)) t) q61 q60 :); have q63 := (Transfer.tr_eq _ _ (ArchKitV.torOp F.arch q5 q6 t) (Op.ofMatrix (FMat F.arch t)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q32)
            (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q62) :); have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 (q2 q64)) :); (Transfer.doneBase q1 _ q65 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
          exact Transfer.doneClose _ _ q68); intro capture); rfl,
    W.raw_center F none (F.site_t none t), h,map_mul,map_mul (mount ..)]

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
