-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Extras
public import OAI.NumberTheory.ShaFiniteness.Jets.Walk

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

section
variable {A B : Obj.{0}} [HIdx A] [HIdx B] {p : HP A B} {K : Type} [Field K]
    [NumberField K] {n : ℕˢ}

lemma Plain.one : Plain n p (1 : Op A K Gate) :=
  ⟨OnPort.one,Op.pure_one,Op.rat_one,isUnit_one⟩

lemma Plain.mul [Fits A n] {X Y : Op A K Gate} (h : Plain n p X) (k : Plain n p Y) :
    Plain n p (X * Y) :=
  ⟨h.onPort.mul k.onPort,h.pure.mul k.pure,h.rat.mul k.rat,h.unit.mul k.unit⟩

end

namespace Workshop

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena)
    (l : Layout u M) (S : Switch D.arena M) (c : Caliber E u)

def drag (i : u.Index) (t : u.Γ) : D.script.R :=
  W.term l S i (D.arena.iso t) none * Op.gate (l.shift (fun m => -(S.β i m • t)))

lemma shift_term (i P a f) : Commute (Op.gate (l.shift f)) (W.term l S i P a) :=
  let h := W.shift_bend l S i f
  ((inverseR h).mul_right ((W.raw_pure ..).commute _).symm).mul_right h

set_option backward.isDefEq.respectTransparency false in
lemma drag_ord (i : Fin u.cap) (t : u.Γ) :
    W.drag l S (some i) t = W.raw S (some i) (D.arena.iso t) none := by
  let f := fun m => S.β (some i) m • t
  rw [drag, ← turn_raw, W.turn_shift l S (some i) (W.raw_pure ..) (l.shift f),
    mul_assoc, ← Op.gate_mul, ← l.shift_add, show (fun m => -_) = -f from rfl,
    add_neg_cancel,l.shift_zero,Op.gate_one,mul_one]
  intro x y g he
  rw [W.raw_center S (some i) (S.site_t _ _), mount_coeff he] at he
  have hj := (W.js (some i)).dyadic
  (suffices q0 : ∀ (capture : ℕ), (∃ (k : ℕ), upDy (Nat.cast capture * Param.jScale u s (some i)) = Nat.cast (nat_lit 2) ^ k) → ∀ (x21 : Type), ∀ (x22 : Port x21 (Grid (Param.lvl u (some i)) × Fin (upDy (Nat.cast capture * Param.jScale u s
     (some i))))), ∀ (x23 : x21), ∀ (x24 : x21), (@Not (@Eq ((ActData.script D).K) (Fixture.stem (Switch.fixture S (some i)) (DFunLike.coe D.arena.iso t).val (upDy (Nat.cast capture * Param.jScale u s (some i))) (x22.get x23)
     (x22.get x24)) 0)) → Switch.gates S l (some i) (x22.get x24).1 = Switch.gates S l (some i) (x22.get x23).1 * Layout.shift l f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q9 := some i
      let q13 := Param.j u q4 s q9
      let q20 := GermKit.U.standard Type
      let q22 := Param.lvl u q9
      let q26 := HFin q13
      let q29 := Station u q4 s q9
      let q35 := HP D.S q29
      let q36 := station W q9
      let q40 := (ActData.script D).S
      have q44 := @ActData.nf E u D
      have q45 := @ActData.gal E u D
      have q46 := Param.instNeZeroNatLvl u q9
      let q47 := shaft (Switch.fixture S q9) (DFunLike.coe D.arena.iso t).val q13
      let q48 := hpGet q36
      let q49 := ieval q48 x
      let q50 := ieval q48 y
      have q51 := @HMatrix.entry._proof_1 q29 q29 ((ActData.script D).K) q47 q49 q50
      have q62 := @shaft._proof_1 E u _ q44 q45 D.arena _ q46 (Switch.fixture S q9) ((DFunLike.coe D.arena.iso t).val) q13
      have q77 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q78 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q77)
      have q79 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q78
      have q80 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q79
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q14 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
        (Param.jScale u s q9)) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q13 _ _ _ q11 q12 :) :); have q15 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => q13 = 2 ^ k) (fun i k => upDy (Nat.cast
        (q2 i) * Param.jScale u s q9) = Nat.cast 2 ^ k) (@Transfer.tr_std q1 Type ℕ) q14 :); have q104 := (fun (q16 : Reidx q1) (q17 : ∀ (i : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2
        (q16.run i)) * Param.jScale u s q9) = Nat.cast 2 ^ k) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (fixed (Grid q22)) _ (fun i => Grid q22) (@Transfer.Prog.models_empty q16.stage)
        (@Transfer.tr_std q16.stage Type (Grid q22)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run i)) * Param.jScale u s q9)) (@Transfer.Prog.models_empty q16.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s q9)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx q1 _ _ _ q2 q3 q16))) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q16.run i)) * Param.jScale u s q9))) q23 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q102 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q16.stage D.S q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q20 _ D.S _ q18 (@Transfer.Prog.models_empty q16.stage) q19 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q29 _ (fun i => Grid q22 × Fin (upDy (Nat.cast (q2
        (q16.run i)) * Param.jScale u s q9))) q21 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q30 :); have q101 := (fun (q32 : Reidx q16.stage) (q33 : (i : ShelfModel.Sample) → Port (q18 (q32.run i))
        (Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run i))) * Param.jScale u s q9)))) (q34 : Rep q32.stage q36 q33) => have q99 := (fun (q37 : Reidx q32.stage) (q38 : (i : ShelfModel.Sample) → q18 (q32.run (q37.run i)))
        (q39 : Rep q37.stage x q38) => have q97 := (fun (q41 : Reidx q37.stage) (q42 : (i : ShelfModel.Sample) → q18 (q32.run (q37.run (q41.run i)))) (q43 : Rep q41.stage y q42) => have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q20 _ (fixed (Grid q22)) _ (fun i => Grid q22) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type (Grid q22)) :); have q53 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q32) q37) q41 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q16.run (q32.run (q37.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (Param.jScale u s q9)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))
        (@Transfer.Prog.models_empty q41.stage) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q16.run
        (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))) q52 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q29 _ (fun i =>
        Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))) (@Transfer.Prog.models_empty q41.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q29 _ (fun i =>
        Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))) q60 q59 :); have q63 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
        (ActData.script D).K) (HMatrix q29 q29 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q29) q29) q47 (fun i =>
        ⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩, Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩) (fun i =>
        Fixture.stem (Switch.fixture S q9) (DFunLike.coe D.arena.iso t).val (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q56) :); have q64 := (Rep.reidx
        (Rep.reidx (Rep.reidx q19 q32) q37) q41 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q40 _ (fun i => q18 (q32.run (q37.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q29 _ (fun i => Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))) q65 q59 :); have q67 := (Rep.reidx
        (@Rep.reidx _ q35 _ q36 q33 q34 q37) q41 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q40 q29) _ q36 _ (fun i => q33 (q37.run (q41.run i))) q66 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q40 q29 q36) _ q68 :); have q70 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q40 q29) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q40) q29) q48 (fun i => ⟨⟨PUnit.unit, q18 (q32.run (q37.run (q41.run i)))⟩, Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run
        (q41.run i))))) * Param.jScale u s q9))⟩) (fun i => (q33 (q37.run (q41.run i))).get) q66 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q40 _ x _ (fun i => q38 (q41.run i)) q70 (Rep.reidx q39 q41) :);
        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q40 q29 q48 x) _ q71 :); have q73 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) (fun ρ =>
        ρ.1.1.2) q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) (HMatrix q29 q29 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q29) q29) q47) q49 (fun i => ⟨⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩, Grid q22 × Fin
        (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩, Fixture.stem (Switch.fixture S q9) (DFunLike.coe D.arena.iso t).val (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run
        (q41.run i))))) * Param.jScale u s q9))⟩) (fun i => (q33 (q37.run (q41.run i))).get (q38 (q41.run i))) q63 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q40 _ y _ q42 q70 q43 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q40 q29 q48 y) _ q74 :); have q76 := (@Transfer.Prog.models_push q41.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
        (ActData.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q29 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) (fun ρ => ρ.1.1.2) q29 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) (HMatrix q29 q29 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q20 Transfer.Prog.empty q29) q29) q47) q49) q50 (fun i => ⟨⟨⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩, Grid q22 × Fin (upDy (Nat.cast (q2 (q16.run
        (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩, Fixture.stem (Switch.fixture S q9) (DFunLike.coe D.arena.iso t).val (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run i))))) * Param.jScale u s q9))⟩, (q33 (q37.run
        (q41.run i))).get (q38 (q41.run i))⟩) (fun i => (q33 (q37.run (q41.run i))).get (q42 i)) q73 q75 :); have q81 := (@Transfer.tr_std q41.stage ((ActData.script D).K) 0 :); have q82 := (Transfer.tr_eq _ _
        (HMatrix.entry q47 q49 q50) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q76) q81 :); have q95 := (fun (q83 : Reidx q41.stage) (q84 : ∀ (i : ShelfModel.Sample), ¬Fixture.stem (Switch.fixture S q9) (DFunLike.coe D.arena.iso t).val
        (upDy (Nat.cast (q2 (q16.run (q32.run (q37.run (q41.run (q83.run i)))))) * Param.jScale u s q9)) ((q33 (q37.run (q41.run (q83.run i)))).get (q38 (q41.run (q83.run i)))) ((q33 (q37.run (q41.run (q83.run i)))).get (q42
        (q83.run i))) = 0) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q16.run (q32.run (q37.run (q41.run (q83.run i)))))) (@Transfer.Prog.models_empty q83.stage)
        (@Rep.reidx _ _ _ _ _ q53 q83) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ D.S _ (fun i => q18 (q32.run (q37.run (q41.run (q83.run i))))) q85 (Rep.reidx q64 q83) :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => Port ρ.2 (Grid q22 × Fin (upDy (Nat.cast ρ.1.2 * Param.jScale u s q9)))) q35 _ q36 _ (fun i => q33 (q37.run (q41.run (q83.run i)))) q86 (Rep.reidx q67 q83) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q40 _ y _ (fun i => q42 (q83.run i)) q87 (Rep.reidx q43 q83) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q40 _ x _ (fun i => q38 (q41.run (q83.run i))) q88 (Rep.reidx (Rep.reidx q39 q41) q83) :);
        have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.gates S l q9 (ρ.1.1.2.get ρ.1.2).1 = Switch.gates S l q9 (ρ.1.1.2.get ρ.2).1 * Layout.shift l f) _ _ q89 :); have q93 := (fun (q91 : ShelfModel.Sample) => q0 _ (q17 (q32.run
        (q37.run (q41.run (q83.run q91))))) _ _ _ _ (q84 q91) :); (Transfer.doneBase q83.stage _ (Transfer.finish _ _ q90 q93) :) :); (Transfer.dischargeProof _ _ _ he _ (Transfer.tr_not _ _ q82) q95 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx (Rep.reidx q19 q32) q37) q97 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q19 q32) q99 :) :); (Transfer.discharge _ _ q35 _ _ q31 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage
        (Type 1) Type) q102 :) :); (Transfer.dischargeProof _ _ _ hj _ q15 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q105 :)
      exact Transfer.doneClose _ _ q107); clear x y he hj; intro capture hj capture capture x y he)
  have hc := (S.site_t (some i) t).stem_copy hj
  rw [Subtype.ext_iff, hc _ _, Packet.center_grid] at he
  split at he
  next hok =>
    rw [← hok,Switch.gates, gates,gates, ← l.shift_add]
    refine congrArg _ (funext fun m => ?_)
    rw [map_add]
    change _ • D.arena.iso.symm (_ + D.arena.iso t) = _
    rw [map_add,AddEquiv.symm_apply_apply,smul_add]; rfl
  exact (he rfl).elim


private lemma shift_sum (f : u.Index → M → u.Γ) :
    (Op.gate (l.shift (fun m => -(∑ i, f i m))) : D.script.R) =
      run (wheel u) (fun i => Op.gate (l.shift (fun m => -(f i m)))) := by
  have h : (wheel u).toFinset = Finset.univ := by ext i; cases i <;> simp [wheel]
  rw [← h]
  clear h
  have nd := wheel_nd u
  generalize wheel u = L at nd ⊢
  induction L with
  | nil => simp; change Op.gate (l.shift 0) = _; simp
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons,run_cons,← ih nd.2, ← Op.gate_mul, ← l.shift_add]
    refine congrArg (Op.gate ∘ l.shift) (funext fun m => ?_)
    rw [Finset.sum_insert (by simpa using nd.1),neg_add]; rfl

lemma final_drag (σ) (t : u.Index → u.Γ) :
    W.ride l S σ (fun i => D.arena.iso (t i)) (fun _ => none) *
      Op.gate (perm D l σ) *
      Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) =
        run (wheel u) (fun i => W.drag l S i (t i)) := by
  unfold ride drag
  rw [mul_assoc _ (Op.gate ((perm D l σ)⁻¹)), ← Op.gate_mul, inv_mul_cancel, Op.gate_one, mul_one,
    shift_sum (f := fun i m => S.β i m • t i),run_mul (wheel_nd u)]
  · rfl
  exact fun _ _ _ => W.shift_term ..

private abbrev FOp (D : ActData E u) (s : ℝ) :=
  HMatrix (Station u D.n s none) (Station u D.n s none) D.K

private def FM (c : ℝ) (B : FOp D s) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s none))) ↥D.K)
    (fun ρ => Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast (delta% (delta% ρ.1).2) * Param.jScale u s none)) * c) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Grid (Param.lvl u none) × Fin (upDy
    (Nat.cast (delta% ρ.2) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s none))) ↥D.K) (FOp D s) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
    (delta% D.toSpectator.2)) B)

private lemma fm_side {c B} (hb : FM (D := D) (s := s) c B) :
    Plain D.n W.pool (mount D.script (W.station none) B) ∧
      W.turn l S none (mount D.script (W.station none) B) =
        mount D.script (W.station none) B := by
  have hc : ((u.j D.n s none : ℝˢ) * std c) ≼ (D.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q3 : (Hy ℝ) := hnatCast (Param.j u D.n s none)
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
                                                                  (std c) q4 rfl q6) :); have q12 := (Tropic.Step.cmp_link q8 q9 q3 q5 (@Sized.bdd _ _ _ (@js E u D s W _)) q11 :); have q15 := (Tropic.Mag.plus _ _ _ _
                                                                  (Tropic.Mag.ofUnit _ _ q9 _ q14) _ (@Tropic.Mag.ofUnit q8 _ q9 _ (@Tropic.Mag.ofMul q8 _ q3 _ (@Tropic.spot_intro q8 _ 3 q3 11 rfl rfl) _ _
                                                                  (@Tropic.spot_intro q8 _ 4 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 1 q4 11 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q9 q4 q5 q1))) :); have q18 := (fun
                                                                  (q16 : Tropic.Good q8 false false (std c)) => Tropic.Step.cmp_z q8 q9 q4 q5 q1 (Tropic.Step.prod_right q8 q3 (std c) q4 rfl q16) :); have q19 := (Tropic.Mag.weak _ _ _ q9 _ _
                                                                  (@Tropic.spot_intro q8 _ 4 _ 11 rfl rfl) _ _ q13 (@And.left _ _ (@trop_std c)) q18 (Tropic.Mag.rootMark q8 q9) :); have q20 := (Tropic.Mag.plus _ _ _ _
                                                                  (@Tropic.Mag.weak q8 _ q9 q9 q3 _ (@Tropic.spot_intro q8 _ 3 q3 11 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 0 q5 11 rfl rfl) (@Sized.bdd _ _ _ (@js E u D s W _)) q11
                                                                  (@Tropic.Mag.rootMark q8 q9)) _ q19 :); have q24 := (Tropic.Mag.forceOut _ _ _ q9 _ _ q21 _ _ q22 q1 q12 _ (Tropic.Mag.plus _ _ _ _ q15 _ q20) q23 :);
                                                                  (Tropic.Mag.finish _ _ q24 :)
                                                                exact byContradiction q25)
  have hp : Plain D.n (W.station none) (mount D.script (W.station none) B) := by
    refine mount_plain ?_ ?_ hc
    · (suffices q0 : ∀ (capture : ℕ), ∀ {x14 : Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) ↥D.K}, (@Margin D.K
         (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (@instFintypeProd (Grid (Param.lvl u none)) (Fin (upDy (Nat.cast capture * Param.jScale u s none))) (@Grid.instFintype
         (Param.lvl u none) FM._proof_1) _) _ (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast capture * Param.jScale u s none)) * c) x14) → Tag x14 (Nat.cast (upDy (Nat.cast capture * Param.jScale u s none)) * c) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          have q8 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * Param.jScale u s none)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ)) := dyLen._proof_1 q4 (Param.jScale u s none)
          let q10 := Param.j u q4 s none
          let q13 := HFin q10
          let q16 := Station u q4 s none
          have q23 : (NeZero (Param.lvl u none)) := Param.instNeZeroNatLvl u none
          let q37 : (Hy ℝ) := hnatCast q10
          have q38 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q10)
            (fixed ℝ)) := @hnatCast._proof_1 ℝ Real.instNatCast q10
          have q42 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
            (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty q37) (std c)) (fixed ℝ)) := @instMulHy._proof_1 ℝ Real.instMul q37 (std c)
          let q44 := q37 * std c
          have q53 : (∀ (q1 : ShelfModel.Stage), Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std ℕ) q4) (HTag B q44)) := fun (q1 : ShelfModel.Stage) =>
            have q5 : (Rep q1 (std (Grid (Param.lvl u none))) fun (x : ShelfModel.Sample) => Grid (Param.lvl u none)) := (@Transfer.tr_std q1 Type (Grid (Param.lvl u none)) :);
            have q6 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed (Grid (Param.lvl u none)))) fun (i : ShelfModel.Sample) => ⟨(), Grid
              (Param.lvl u none)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u none))) _ (fun (i : ShelfModel.Sample) => Grid (Param.lvl u none))
            (@Transfer.Prog.models_empty q1) q5 :); have q51 : (∀ (q2 : ShelfModel.Sample → ℕ), Rep q1 q4 q2 → Transfer.Need q1 ShelfModel.Stage.first (HTag B q44)) := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) =>
            have q7 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 : (Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun
                                                                          (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * Param.jScale u s none)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4)
                                                                          (fixed ℕ) q8) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) ()
                                                                          (q2 i)).2 * Param.jScale u s none)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s none)) _ q7 :);
            have q11 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q10) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast
              (q2 i) * Param.jScale u s none)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q10 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 i) * Param.jScale u s none))
            (@Transfer.Prog.models_empty q1) q9 :); have q12 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)))
                                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q10)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.mk
                                                      (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q11 :);
            have q14 : (Transfer.Prog.Models q1 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
              (GermKit.U.standard Type) Transfer.Prog.empty (fixed (Grid (Param.lvl u none)))) q13) fun (i : ShelfModel.Sample) => ⟨⟨(), Grid (Param.lvl u none)⟩, Fin (upDy (Nat.cast
              (q2 i) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) _ q13 _ (fun (i : ShelfModel.Sample) => Fin (upDy (Nat.cast
            (q2 i) * Param.jScale u s none))) q6 q12 :); have q15 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
                                                           (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push
                                                           ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                           (GermKit.U.standard Type) Transfer.Prog.empty (fixed (Grid (Param.lvl u none)))) q13)) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst
                                                           (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none)))
                                                           (Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) × Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                                                           (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none))) (Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) _ _ q14 :); have q17 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q16) fun
                                                                                    (i : ShelfModel.Sample) => ⟨(), Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ q16 _ (fun (i : ShelfModel.Sample) => Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) (@Transfer.Prog.models_empty q1) q15 :);
            have q18 : (Transfer.Prog.Models q1 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
              (GermKit.U.standard Type) Transfer.Prog.empty q16) q16) fun (i : ShelfModel.Sample) => ⟨⟨(), Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))⟩, Grid (Param.lvl u none) × Fin (upDy (Nat.cast
              (q2 i) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) _ q16 _ (fun (i : ShelfModel.Sample) => Grid (Param.lvl u none) × Fin (upDy (Nat.cast
            (q2 i) * Param.jScale u s none))) q17 q15 :); have q19 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix
                                                            (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) ↥D.K) (Transfer.Prog.push
                                                            ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                            (GermKit.U.standard Type) Transfer.Prog.empty q16) q16)) fun (i : ShelfModel.Sample) => Matrix (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
                                                            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none) × Fin (upDy
                                                            (Nat.cast (q2 i) * Param.jScale u s none)))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none)))))) (Sigma.snd (β := fun
                                                            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none) × Fin (upDy
                                                            (Nat.cast (q2 i) * Param.jScale u s none)))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) ↥D.K) := (Transfer.Prog.rep_readType _ (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q18 :);
            have q50 : (∀ (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run i)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2
              (q20.run i)) * Param.jScale u s none))) ↥D.K), Rep q20.stage B q21 → Transfer.Need q20.stage ShelfModel.Stage.first (HTag B q44)) := (fun (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → Matrix (Grid (Param.lvl u none) × Fin
            (upDy (Nat.cast (q2 (q20.run i)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run i)) * Param.jScale u s none))) ↥D.K) (q22 : Rep q20.stage B q21) =>
            have q24 : (Transfer.Tr q20.stage (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid
              (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun
              (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) => Margin (fun (x y : Grid (Param.lvl u none) × Fin
              (upDy (Nat.cast (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy
              (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K).snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (ρ.fst (β := fun
              (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun
              (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K).snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none)) * c) (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast
              (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K))) (Transfer.Prog.push
              ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast
              (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (FOp D s) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) B)) fun (i : ShelfModel.Sample) => Margin (K := D.K)
              (fun (x y : Grid (Param.lvl u none) × Fin (upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun
              (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix
              (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
              ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q20.run i))) (q21 i)))) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ)
              (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd
              (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
              ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q20.run i)))
              (q21 i)))) * Param.jScale u s none)) * c) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid
              (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd
              (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) ()
              (q2 (q20.run i))) (q21 i)))) := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast ρ.2 * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy
            (Nat.cast ρ.2 * Param.jScale u s none))) ↥D.K) => Margin (fun (x y : Grid (Param.lvl u none) × Fin (upDy (Nat.cast ρ.1.2 * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy
            (Nat.cast ρ.1.2 * Param.jScale u s none)) * c) ρ.2) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q21 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q1 _ _ _ q2 q3 q20)) q22) :); have q49 : (∀ (q25 : Reidx q20.stage), (∀ (i : ShelfModel.Sample), Margin (fun (x y : Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run
                                                        (q25.run i))) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)) * c) (q21
                                                        (q25.run i))) → Transfer.Need q25.stage ShelfModel.Stage.first (HTag B q44)) := (fun (q25 : Reidx q20.stage) (q26 : ∀ (i : ShelfModel.Sample), Margin (fun (x y : Grid
            (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)) * c) (q21 (q25.run i))) =>
            have q27 : (Rep q25.stage (std (Grid (Param.lvl u none))) fun (x : ShelfModel.Sample) => Grid (Param.lvl u none)) := (@Transfer.tr_std q25.stage Type (Grid (Param.lvl u none)) :);
            have q28 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed (Grid (Param.lvl u none)))) fun (i : ShelfModel.Sample) => ⟨(), Grid
              (Param.lvl u none)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u none))) _ (fun (i : ShelfModel.Sample) => Grid (Param.lvl u none))
            (@Transfer.Prog.models_empty q25.stage) q27 :); have q29 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2
                                                              (q20.run (q25.run i))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => q2 (q20.run (q25.run i)))
            (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q20) q25) :); have q30 : (Rep q25.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun
                                                                                             (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * Param.jScale u s none)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
                                                                                             (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q8) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2
                                                                                             (q20.run (q25.run i)))).2 * Param.jScale u s none)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s none)) _ q29 :);
            have q31 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q10) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast (q2 (q20.run
              (q25.run i))) * Param.jScale u s none)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q10 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))
            (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 : (Rep q25.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun
                                                              (x : PUnit.{1}) => ℕ))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q10)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun
                                                              (x : PUnit.{1}) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun
            (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q31 :); have q33 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                                (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed (Grid (Param.lvl u none)))) q13) fun (i : ShelfModel.Sample) =>
                                                                ⟨⟨(), Grid (Param.lvl u none)⟩, Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) =>
            Type) (GermKit.U.standard Type) _ q13 _ (fun (i : ShelfModel.Sample) => Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))) q28 q32 :);
            have q34 : (Rep q25.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
              Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
              (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed (Grid (Param.lvl u none)))) q13)) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type)
              (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none))) (Fin (upDy (Nat.cast (q2 (q20.run
              (q25.run i))) * Param.jScale u s none))))) × Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid
              (Param.lvl u none))) (Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) _ _ q33 :);
            have q35 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q16) fun (i : ShelfModel.Sample) => ⟨(), Grid (Param.lvl u none) × Fin (upDy
              (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ q16 _ (fun (i : ShelfModel.Sample) => Grid (Param.lvl u none) × Fin
            (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))) (@Transfer.Prog.models_empty q25.stage) q34 :);
            have q36 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Matrix ρ.snd ρ.snd ↥D.K) (HMatrix q16 q16 ↥D.K) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
              Type) (GermKit.U.standard Type) Transfer.Prog.empty q16) B) fun (i : ShelfModel.Sample) => ⟨⟨(), Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))⟩, q21
              (q25.run i)⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Matrix ρ.2 ρ.2 ↥D.K) (HMatrix q16 q16 ↥D.K) _ B _ (fun (i : ShelfModel.Sample) => q21 (q25.run i)) q35 (@Rep.reidx _ _ _ B q21 q22 q25) :);
            have q39 : (Rep q25.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun
              (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q10) (fixed ℝ) q38) fun (i : ShelfModel.Sample) => Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q20.run
              (q25.run i))) * Param.jScale u s none))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q10) _ q31 :);
            have q40 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty q37) fun (i : ShelfModel.Sample) => ⟨(), Nat.cast (upDy (Nat.cast (q2 (q20.run
              (q25.run i))) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ q37 _ (fun (i : ShelfModel.Sample) => Nat.cast (upDy (Nat.cast (q2 (q20.run
            (q25.run i))) * Param.jScale u s none))) (@Transfer.Prog.models_empty q25.stage) q39 :);
            have q41 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty q37)
              (std c)) fun (i : ShelfModel.Sample) => ⟨⟨(), Nat.cast (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))⟩, c⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) _ (std c) _ (fun
            (i : ShelfModel.Sample) => c) q40 (@Transfer.tr_std q25.stage ℝ c) :); have q43 : (Rep q25.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun
                                                                                     (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
                                                                                     (fixed ℝ) Transfer.Prog.empty q37) (std c)) (fixed ℝ) q42) fun (i : ShelfModel.Sample) => HMul.hMul (α := ℝ) (Sigma.mk (β := fun
                                                                                     (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (upDy (Nat.cast (q2 (q20.run
                                                                                     (q25.run i))) * Param.jScale u s none)))) c).1.2 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast
                                                                                     (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)))) c).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q37
            (std c)) _ q41 :); have q45 : (Transfer.Prog.Models q25.stage (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.snd ρ.snd ↥D.K) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.snd ρ.snd ↥D.K) => ℝ) (fixed ℝ)
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Matrix ρ.snd ρ.snd ↥D.K) (HMatrix q16 q16 ↥D.K) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                 (GermKit.U.standard Type) Transfer.Prog.empty q16) B) q44) fun (i : ShelfModel.Sample) => ⟨⟨⟨(), Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))⟩, q21
                                 (q25.run i)⟩, Nat.cast (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)) * c⟩) := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 ↥D.K) => ℝ)
            (fixed ℝ) _ q44 _ (fun (i : ShelfModel.Sample) => Nat.cast (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)) * c) q36 q43 :);
            have q46 : (Transfer.Tr q25.stage (Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) × ℝ) (fun
              (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) × ℝ) => Tag (ρ.fst (β := fun (x : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd
              (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ).snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) =>
              Type)) ↥D.K)) (ρ.snd (β := fun (x : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ))) (Transfer.Prog.push
              ((ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type))
              (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun
              (x : PUnit.{1}) => Type)) ↥D.K) (HMatrix q16 q16 ↥D.K) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q16) B) q44)) fun (i : ShelfModel.Sample) => Tag (K := D.K)
              (ι := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.fst (β := fun
              (x : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun
              (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) =>
              Type)) ↥D.K) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)))) (q21 (q25.run i))) (Nat.cast (upDy (Nat.cast (q2 (q20.run
              (q25.run i))) * Param.jScale u s none)) * c))))) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.fst (β := fun
              (x : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun
              (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) =>
              Type)) ↥D.K) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)))) (q21 (q25.run i))) (Nat.cast (upDy (Nat.cast (q2 (q20.run
              (q25.run i))) * Param.jScale u s none)) * c)))) (Sigma.snd (β := fun (x : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (Sigma.mk
              (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (ρ.snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix (ρ.snd (β := fun
              (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none))))
              (q21 (q25.run i))) (Nat.cast (upDy (Nat.cast (q2 (q20.run (q25.run i))) * Param.jScale u s none)) * c)))) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 ↥D.K) × ℝ) =>
            Tag ρ.1.2 ρ.2) _ _ q45 :); have q48 : (HTag B q44) := (Transfer.finish (HTag B q44) _ q46 (fun (q47 : ShelfModel.Sample) => q0 _ (q26 q47)) :); (Transfer.doneBase q25.stage _ q48 :) :);
            (Transfer.dischargeProof _ _ _ hb _ q24 q49 :) :); (Transfer.discharge _ _ (FOp D s) _ _ q19 q50 :) :);
            have q52 : (Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std ℕ) q4) (HTag B q44)) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :); (q52 :)
          exact Transfer.doneClose _ _ q53); clear B hb; intro capture B hb); exact hb.tag
    · (suffices q0 : ∀ (capture : ℕ) {B : Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) ↥D.K}, Margin (fun x y =>
         x.1 = y.1) (Nat.cast (upDy (Nat.cast capture * Param.jScale u s none)) * c) B → IsUnit B from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := Param.lvl u none
          let q6 := fixed (Grid q5)
          have q9 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * Param.jScale u s none)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ)) := dyLen._proof_1 q4 (Param.jScale u s none)
          let q11 := Param.j u q4 s none
          let q14 := HFin q11
          let q17 := Station u q4 s none
          have q24 : (NeZero q5) := Param.instNeZeroNatLvl u none
          have q36 : (@Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.1.2) × Fintype ρ.1.2) (fun ρ => Fintype (ρ.1.1.1.2 × ρ.1.1.2)) (fun
            (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.1.2) × Fintype ρ.1.2) => @inferInstance (Fintype (ρ.1.1.1.2 × ρ.1.1.2)) (@instFintypeProd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)) (Transfer.Prog.push
            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Fintype ρ.1.2) (FintObj q14) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxFin) idxFin) (FintObj
            (ProdObj q6 q14))) := @instHIdxProdObj._proof_1 q6 q14 (instHIdxFixedOfFintypeOfDecidableEq (Grid q5)) (instHIdxHFin q11)
          have q37 : (Transfer.Prog.Fits PUnit.{1} (fun (ρ : PUnit.{1}) => Fintype (Grid q5)) (fun (ρ : PUnit.{1}) => inferInstance) Transfer.Prog.empty (FintObj (fixed (Grid q5)))) := @instHIdxFixedOfFintypeOfDecidableEq._proof_1
            (Grid q5) Grid.instFintype
          have q40 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fintype (Fin ρ.2)) (fun (ρ : (_ : PUnit.{1}) × ℕ) => inferInstance) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q11) (FintObj (HFin q11))) := instHIdxHFin._proof_1 q11
          have q44 : (@Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.1.2) × DecidableEq ρ.1.2) (fun ρ => DecidableEq (ρ.1.1.1.2 × ρ.1.1.2)) (fun
            (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.1.2) × DecidableEq ρ.1.2) => @inferInstance (DecidableEq (ρ.1.1.1.2 × ρ.1.1.2)) (fun (a : ρ.1.1.1.2 × ρ.1.1.2) => fun (b : ρ.1.1.1.2 × ρ.1.1.2) =>
            @instDecidableEqProd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2 a b)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.1.2) (fun ρ => DecidableEq ρ.1.2) (DecEqObj q14) (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => DecidableEq ρ.1.2) (DecEqObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxDec) idxDec) (DecEqObj (ProdObj q6 q14))) := @instHIdxProdObj._proof_2 q6 q14 (instHIdxFixedOfFintypeOfDecidableEq (Grid q5)) (instHIdxHFin q11)
          have q45 : (Transfer.Prog.Fits PUnit.{1} (fun (ρ : PUnit.{1}) => DecidableEq (Grid q5)) (fun (ρ : PUnit.{1}) => inferInstance) Transfer.Prog.empty (DecEqObj (fixed (Grid q5)))) := @instHIdxFixedOfFintypeOfDecidableEq._proof_2
            (Grid q5) (fun (a b : Grid q5) => Subtype.instDecidableEq a b)
          have q48 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => DecidableEq (Fin ρ.2)) (fun (ρ : (_ : PUnit.{1}) × ℕ) => inferInstance) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q11) (DecEqObj (HFin q11))) := instHIdxHFin._proof_2 q11
          have q60 : (∀ (q1 : ShelfModel.Stage), @Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std ℕ) q4) (@Transfer.Prog.readProp
            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (fun
            (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid
            (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd)
            (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
            ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B))) := fun (q1 : ShelfModel.Stage) =>
            have q7 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) fun (i : ShelfModel.Sample) => ⟨(), Grid q5⟩) := (Transfer.Prog.models_push _ (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ q6 _ (fun (i : ShelfModel.Sample) => Grid q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q5)) :);
            have q58 : (∀ (q2 : ShelfModel.Sample → ℕ), (Rep q1 q4 q2) → @Transfer.Need q1 ShelfModel.Stage.first (@Transfer.Prog.readProp
              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (fun
              (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid
              (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd)
              (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B))) := (fun (q2 : ShelfModel.Sample → ℕ)
            (q3 : Rep q1 q4 q2) => have q8 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 i⟩) := (Transfer.Prog.models_push _ (fun
            (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 : (Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun
                                                                                                (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * Param.jScale u s none)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
                                                                                                (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q9) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) ()
                                                                                                (q2 i)).2 * Param.jScale u s none)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s none)) _ q8 :);
            have q12 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q11) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast
              (q2 i) * Param.jScale u s none)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q11 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 i) * Param.jScale u s none))
            (@Transfer.Prog.models_empty q1) q10 :); have q13 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)))
                                                       (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q11)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.mk
                                                       (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q12 :);
            have q15 : (Transfer.Prog.Models q1 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
              (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) fun (i : ShelfModel.Sample) => ⟨⟨(), Grid q5⟩, Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) =>
            Type) (GermKit.U.standard Type) _ q14 _ (fun (i : ShelfModel.Sample) => Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) q7 q13 :);
            have q16 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
              Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
              (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14)) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
              (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid q5)) (Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) × Sigma.snd
              (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid q5)) (Fin (upDy (Nat.cast
              (q2 i) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) _ _ q15 :);
            have q18 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) fun (i : ShelfModel.Sample) => ⟨(), Grid q5 × Fin (upDy (Nat.cast
              (q2 i) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ q17 _ (fun (i : ShelfModel.Sample) => Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none)))
            (@Transfer.Prog.models_empty q1) q16 :); have q19 : (Transfer.Prog.Models q1 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
                                                       (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) q17) fun (i : ShelfModel.Sample) => ⟨⟨(), Grid q5 × Fin (upDy (Nat.cast
                                                       (q2 i) * Param.jScale u s none))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
            (GermKit.U.standard Type) _ q17 _ (fun (i : ShelfModel.Sample) => Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) q18 q16 :);
            have q20 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix (ρ.fst (β := fun
              (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) ↥D.K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
              Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) q17)) fun (i : ShelfModel.Sample) => Matrix (Sigma.snd (β := fun (x : PUnit.{1}) =>
              Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid q5 × Fin (upDy (Nat.cast
              (q2 i) * Param.jScale u s none)))) (Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none)))))) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type)
              (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none)))) (Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))))) ↥D.K) := (Transfer.Prog.rep_readType _ (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q19 :); have q57 : (∀ (q21 : Reidx q1), ∀ (q22 : (i : ShelfModel.Sample) → Matrix (Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run i)) * Param.jScale u s none)))
                                                                                              (Grid q5 × Fin (upDy (Nat.cast (q2
                                                                                              (q21.run i)) * Param.jScale u s none))) ↥D.K), (Rep q21.stage B q22) → @Transfer.Need q21.stage ShelfModel.Stage.first (@Transfer.Prog.readProp
                                                                                              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (fun
                                                                                              (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit
                                                                                              (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K)
                                                                                              (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push
                                                                                              ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K)
                                                                                              (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17)
                                                                                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                              (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B))) := (fun (q21 : Reidx q1) (q22 : (i : ShelfModel.Sample) → Matrix
            (Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run i)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run i)) * Param.jScale u s none))) ↥D.K) (q23 : Rep q21.stage B q22) =>
            have q25 : (Transfer.Tr q21.stage (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast
              (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none)))
              (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) => Margin (fun (x y : Grid q5 × Fin (upDy (Nat.cast (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin
              (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K).snd (β := fun (x : PUnit.{1}) =>
              ℕ)) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none)))
              (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K).snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none)) * c) (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix
              (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K))) (Transfer.Prog.push
              ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun
              (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (FOp D s) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) B)) fun (i : ShelfModel.Sample) => Margin (K := D.K) (fun
              (x y : Grid q5 × Fin (upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
              ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast
              (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2
              (q21.run i))) (q22 i)))) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast
              (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix
              (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun
              (x : PUnit.{1}) => ℕ) () (q2 (q21.run i))) (q22 i)))) * Param.jScale u s none)) * c) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
              ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast
              (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * Param.jScale u s none))) ↥D.K) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2
              (q21.run i))) (q22 i)))) := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid q5 × Fin (upDy (Nat.cast ρ.2 * Param.jScale u s none))) (Grid q5 × Fin (upDy
            (Nat.cast ρ.2 * Param.jScale u s none))) ↥D.K) => Margin (fun (x y : Grid q5 × Fin (upDy (Nat.cast ρ.1.2 * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast ρ.1.2 * Param.jScale u s none)) * c) ρ.2) _ _
            (@Transfer.Prog.models_push _ _ _ _ _ B _ q22 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q21)) q23) :);
            have q56 : (∀ (q26 : Reidx q21.stage), (∀ (i : ShelfModel.Sample), Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none)) * c) (q22
              (q26.run i))) → @Transfer.Need q26.stage ShelfModel.Stage.first (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (fun
              (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid
              (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd)
              (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B))) := (fun (q26 : Reidx q21.stage)
            (q27 : ∀ (i : ShelfModel.Sample), Margin (fun (x y : Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q21.run
            (q26.run i))) * Param.jScale u s none)) * c) (q22 (q26.run i))) => have q28 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) fun
                                                                                 (i : ShelfModel.Sample) => ⟨(), Grid q5⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ q6 _ (fun
            (i : ShelfModel.Sample) => Grid q5) (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage Type (Grid q5)) :);
            have q29 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 (q21.run (q26.run i))⟩) := (Transfer.Prog.models_push _
            (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => q2 (q21.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q21) q26) :);
            have q30 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * Param.jScale u s none))
              (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q9) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q21.run
              (q26.run i)))).2 * Param.jScale u s none)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s none)) _ q29 :);
            have q31 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q11) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast (q2 (q21.run
              (q26.run i))) * Param.jScale u s none)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q11 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))
            (@Transfer.Prog.models_empty q26.stage) q30 :); have q32 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun
                                                              (x : PUnit.{1}) => ℕ))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q11)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun
                                                              (x : PUnit.{1}) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun
            (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q31 :); have q33 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                                (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) fun (i : ShelfModel.Sample) => ⟨⟨(), Grid q5⟩, Fin (upDy
                                                                (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) _ q14 _
            (fun (i : ShelfModel.Sample) => Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))) q28 q32 :);
            have q34 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
              Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
              (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14)) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun
              (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid q5)) (Fin (upDy (Nat.cast (q2 (q21.run
              (q26.run i))) * Param.jScale u s none))))) × Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (Grid q5)) (Fin
              (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2) _ _ q33 :);
            have q35 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) fun (i : ShelfModel.Sample) => ⟨(), Grid q5 × Fin (upDy (Nat.cast (q2
              (q21.run (q26.run i))) * Param.jScale u s none))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) _ q17 _ (fun (i : ShelfModel.Sample) => Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run
            (q26.run i))) * Param.jScale u s none))) (@Transfer.Prog.models_empty q26.stage) q34 :);
            have q38 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => Fintype (Grid q5)) (Transfer.Prog.read PUnit.{1} (fun (ρ : PUnit.{1}) => Fintype (Grid q5)) (fun (ρ : PUnit.{1}) => inferInstance) Transfer.Prog.empty (FintObj
              (fixed (Grid q5))) q37) fun (i : ShelfModel.Sample) => inferInstance) := (Transfer.Prog.rep_read _ _ _ _ _ q37 _ (@Transfer.Prog.models_empty q26.stage) :);
            have q39 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Fintype ρ.fst.snd) (FintObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
              (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxFin) fun (i : ShelfModel.Sample) =>
              ⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩) := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxFin (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩) (fun
            (i : ShelfModel.Sample) => inferInstance) q33 q38 :); have q41 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => Fintype (Fin (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q21.run
                                                                    (q26.run i))) * Param.jScale u s none))).2)) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fintype (Fin ρ.2)) (fun
                                                                    (ρ : (_ : PUnit.{1}) × ℕ) => inferInstance) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (FintObj (HFin q11)) q40) fun
                                                                    (i : ShelfModel.Sample) => inferInstance) := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q11) _ q31 :);
            have q42 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.fst.snd) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.fst.snd) => Fintype ρ.fst.snd)
              (FintObj q14) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Fintype ρ.fst.snd) (FintObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
              (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxFin) idxFin) fun (i : ShelfModel.Sample) =>
              ⟨⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩) := (@Transfer.Prog.models_push q26.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Fintype ρ.1.2) => Fintype ρ.1.2) (FintObj q14) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Fintype ρ.1.2) (FintObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxFin) idxFin (fun (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run
            (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩) (fun (i : ShelfModel.Sample) => inferInstance) q39 q41 :);
            have q43 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
              (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run
              (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩) := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Fintype ρ.2) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin (fun (i : ShelfModel.Sample) => ⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩) (fun
            (i : ShelfModel.Sample) => inferInstance) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q42) :);
            have q46 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => DecidableEq (Grid q5)) (Transfer.Prog.read PUnit.{1} (fun (ρ : PUnit.{1}) => DecidableEq (Grid q5)) (fun (ρ : PUnit.{1}) => inferInstance) Transfer.Prog.empty
              (DecEqObj (fixed (Grid q5))) q45) fun (i : ShelfModel.Sample) => inferInstance) := (Transfer.Prog.rep_read _ _ _ _ _ q45 _ (@Transfer.Prog.models_empty q26.stage) :);
            have q47 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => DecidableEq ρ.fst.snd) (DecEqObj q6) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxDec) fun
              (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩) := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => DecidableEq ρ.1.2) (DecEqObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxDec (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩) (fun
            (i : ShelfModel.Sample) => inferInstance) q33 q46 :); have q49 : (Rep q26.stage (α := fun (i : ShelfModel.Sample) => DecidableEq (Fin (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q21.run
                                                                    (q26.run i))) * Param.jScale u s none))).2)) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => DecidableEq (Fin ρ.2)) (fun
                                                                    (ρ : (_ : PUnit.{1}) × ℕ) => inferInstance) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (DecEqObj (HFin q11)) q48) fun
                                                                    (i : ShelfModel.Sample) => inferInstance) := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q11) _ q31 :);
            have q50 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.fst.snd) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.fst.snd) =>
              DecidableEq ρ.fst.snd) (DecEqObj q14) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => DecidableEq ρ.fst.snd) (DecEqObj q6) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxDec) idxDec)
              fun (i : ShelfModel.Sample) => ⟨⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩) := (@Transfer.Prog.models_push q26.stage
            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × DecidableEq ρ.1.2) => DecidableEq ρ.1.2) (DecEqObj q14) (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => DecidableEq ρ.1.2) (DecEqObj q6) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q14) idxDec) idxDec (fun (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy
            (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩) (fun (i : ShelfModel.Sample) => inferInstance) q47 q49 :);
            have q51 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) fun
              (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩) := (@Transfer.Prog.models_push q26.stage
            ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) => DecidableEq ρ.1.2) (DecEqObj q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
            Fintype ρ.2) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast
            (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩) (fun (i : ShelfModel.Sample) => inferInstance) q43 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q50) :);
            have q52 : (Transfer.Prog.Models q26.stage (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) =>
              Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) => DecidableEq ρ.fst.snd)
              (DecEqObj q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
              (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B) fun (i : ShelfModel.Sample) => ⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run
              (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩, q22 (q26.run i)⟩) := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) =>
            Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) (HMatrix q17 q17 ↥D.K) _ B _ (fun (i : ShelfModel.Sample) => q22 (q26.run i)) q51 (@Rep.reidx _ _ _ B q22 q23 q26) :);
            have q53 : (@Transfer.Tr q26.stage (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (fun
              (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid
              (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd)
              (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B)) (fun (i : ShelfModel.Sample) => @IsUnit
              (@Matrix (@Sigma.snd (PUnit.{1}) (fun x => Type) (@Sigma.fst ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (@Sigma.fst
              ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run
              (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩, q22 (q26.run i)⟩))))) (@Sigma.snd (PUnit.{1}) (fun x => Type) (@Sigma.fst ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (@Sigma.fst
              ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (@Sigma.fst ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K)
              (⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩, q22 (q26.run i)⟩))))) ↥D.K) _ (@Sigma.snd
              ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q21.run
              (q26.run i))) * Param.jScale u s none))⟩, inferInstance⟩, inferInstance⟩, q22 (q26.run i)⟩)))) := (Transfer.Prog.tr_readProp _ (fun
            (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) => @IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Semiring.toMonoid (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K)
            (@Matrix.semiring ρ.1.1.1.2 ↥D.K _ ρ.1.1.2 ρ.1.2)) ρ.2) _ _ q52 :); have q55 : (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K)
                                                                                  (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit
                                                                                  (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K)
                                                                                  (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push
                                                                                  ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K)
                                                                                  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
                                                                                  ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                  (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B)) := (Transfer.finish _ _ q53 (fun (q54 : ShelfModel.Sample) => q0 _ (q27 q54)) :);
            (Transfer.doneBase q26.stage _ q55 :) :); (Transfer.dischargeProof _ _ _ hb _ q25 q56 :) :); (Transfer.discharge _ _ (FOp D s) _ _ q20 q57 :) :);
            have q59 : (@Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std ℕ) q4) (@Transfer.Prog.readProp
              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (fun
              (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd) × Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) => @IsUnit (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Semiring.toMonoid
              (Matrix ρ.fst.fst.fst.snd ρ.fst.fst.fst.snd ↥D.K) (@Matrix.semiring ρ.fst.fst.fst.snd ↥D.K _ ρ.fst.fst.snd ρ.fst.snd)) ρ.snd) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) × DecidableEq ρ.fst.snd)
              (fun ρ => Matrix ρ.fst.fst.snd ρ.fst.fst.snd ↥D.K) (HMatrix q17 q17 ↥D.K) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.snd) (fun ρ => DecidableEq ρ.fst.snd) (DecEqObj q17) (Transfer.Prog.push
              ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.snd) (FintObj q17) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17) idxFin) idxDec) B))) := (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q58 :); (q59 :)
          exact Transfer.doneClose _ _ q60); clear B hb; intro capture B hb); exact hb.unit
  refine ⟨⟨hp.onPort.larger,hp.pure,hp.rat,hp.unit⟩,
    W.turn_fixed l S none mount_pure (fun _ _ _ h => ?_)⟩
  rw [mount_coeff h] at h
  (suffices q0 : ∀ (capture : ℕ), ∀ {x20 : Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) ↥D.K}, (@Margin D.K (Grid
     (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (@instFintypeProd (Grid (Param.lvl u none)) (Fin (upDy (Nat.cast capture * Param.jScale u s none))) (@Grid.instFintype (Param.lvl u none) FM._proof_1) _) _
     (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast capture * Param.jScale u s none)) * c) x20) → ∀ (x22 : Type), ∀ (x23 : Port x22 (Grid (Param.lvl u none) × Fin (upDy
     (Nat.cast capture * Param.jScale u s none)))), ∀ (x24 : x22), ∀ (x25 : x22), (@Not (@Eq ((ActData.script D).K) (x20 (x23.get x24) (x23.get x25)) 0)) → (x23.get x24).1 = (x23.get x25).1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      let q4 := D.n
      let q5 := Param.lvl u none
      let q6 := GermKit.U.standard Type
      let q7 := fixed (Grid q5)
      let q8 := fun (i : ShelfModel.Sample) => Grid q5
      let q10 := Param.jScale u s none
      have q12 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * q10)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ)) := dyLen._proof_1 q4 q10
      let q14 := Param.j u q4 s none
      let q17 := HFin q14
      let q19 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
      let q20 := Station u q4 s none
      let q24 := fun (x : ℂ) => x ∈ D.K
      have q29 : (NeZero q5) := Param.instNeZeroNatLvl u none
      let q35 := D.S
      let q48 := HP q35 q20
      let q49 := station W none
      let q53 := (ActData.script D).S
      let q57 := hpGet q49
      let q58 := ieval q57 qi1
      let q59 := ieval q57 qi2
      let q60 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2 (ActData.script D).K
      have q61 : (Transfer.Prog.Fits ((ρ : (ρ : Sigma q60) × ρ.1.1.2) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : Sigma q60) × ρ.1.1.2) × ρ.1.1.2) => (ActData.script D).K) (fun (ρ : (ρ : (ρ : Sigma q60) × ρ.1.1.2) × ρ.1.1.2) => ρ.1.1.2 ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : Sigma q60) × ρ.1.1.2) (fun (ρ : (ρ : Sigma q60) × ρ.1.1.2) => ρ.1.1.2) q20 (Transfer.Prog.push (Sigma q60) (fun (ρ : Sigma q60) => ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q60
        (HMatrix q20 q20 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q20) q20) B) q58) q59) (fixed (ActData.script D).K)) := @HMatrix.entry._proof_1 q20 q20 ((ActData.script D).K) B q58 q59
      have q78 : (Transfer.Prog.Fits ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => ρ.1.1.2 → ρ.1.2) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => ρ.2.get) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2) (HP q53 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q49)
        (Arr q53 q20)) := @hpGet._proof_1 q53 q20 q49
      have q82 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q53 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q53) q20) q57) qi1) q20) := @ieval._proof_1 q53 q20 q57 qi1
      have q86 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q53 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q53) q20) q57) qi2) q20) := @ieval._proof_1 q53 q20 q57 qi2
      have q89 : (SubfieldClass (IntermediateField ℚ ℂ) ℂ) := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q90 : (SubsemiringClass (IntermediateField ℚ ℂ) ℂ) := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q89)
      have q91 : (AddSubmonoidClass (IntermediateField ℚ ℂ) ℂ) := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q90
      have q92 : (ZeroMemClass (IntermediateField ℚ ℂ) ℂ) := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q91
      let q97 := hpGet q49
      let q98 := ieval q97 qi1
      have q107 : (Transfer.Prog.Fits ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => ρ.1.1.2 → ρ.1.2) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => ρ.2.get) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2) (HP q35 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q49)
        (Arr q35 q20)) := @hpGet._proof_1 q35 q20 q49
      have q112 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q35 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q35) q20) q97) qi1) q20) := @ieval._proof_1 q35 q20 q97 qi1
      let q114 := ProdObj q7 q17
      have q116 : (Transfer.Prog.Fits (Sigma q19) (fun (ρ : Sigma q19) => ρ.1.1.2) (fun (ρ : Sigma q19) => ρ.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 (ProdObj q7 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q98) q7) := @ifst._proof_1 q7 q17 q98
      let q118 := ieval q97 qi2
      have q119 : (Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q35 q20)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q35) q20) q97) qi2) q20) := @ieval._proof_1 q35 q20 q97 qi2
      have q122 : (Transfer.Prog.Fits (Sigma q19) (fun (ρ : Sigma q19) => ρ.1.1.2) (fun (ρ : Sigma q19) => ρ.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 (ProdObj q7 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q118) q7) := @ifst._proof_1 q7 q17 q118
      have q142 : (∀ (q1 : ShelfModel.Stage), Transfer.Need q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std Type) q35) (std ℕ) q4) (ifst q98 = ifst q118)) := fun (q1 : ShelfModel.Stage) =>
        have q9 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) fun (i : ShelfModel.Sample) => ⟨(), q8 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) =>
        Type) q6 _ q7 _ q8 (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q5)) :);
        have q140 : (∀ (q2 : ShelfModel.Sample → ℕ), Rep q1 q4 q2 → Transfer.Need q1 (Transfer.charge ShelfModel.Stage.first (std Type) q35) (ifst q98 = ifst q118)) := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) =>
        have q11 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 : (Rep q1 (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) =>
                                                                      upDy (Nat.cast ρ.2 * q10)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q12) fun (i : ShelfModel.Sample) => upDy
                                                                      (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 i)).2 * q10)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q11 :);
        have q15 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast (q2 i) * q10)⟩) := (Transfer.Prog.models_push _ (fun
        (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q14 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 i) * q10)) (@Transfer.Prog.models_empty q1) q13 :);
        have q16 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun (x : PUnit.{1}) => ℕ))) (Transfer.Prog.push PUnit.{1} (fun
          (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast
          (q2 i) * q10))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q15 :);
        have q18 : (Transfer.Prog.Models q1 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q8 i⟩, Fin (upDy (Nat.cast (q2 i) * q10))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q17 _ (fun (i : ShelfModel.Sample) => Fin (upDy (Nat.cast
        (q2 i) * q10))) q9 q16 :); let q21 := (fun (i : ShelfModel.Sample) => Grid q5 × Fin (upDy (Nat.cast (q2 i) * q10)) :);
        have q22 : (Transfer.Prog.Models q1 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) fun (i : ShelfModel.Sample) => ⟨(), q21 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) =>
        Type) q6 _ q20 _ q21 (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_readType _ q19 _ _ q18) :);
        have q23 : (Transfer.Prog.Models q1 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q21 i⟩, q21 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q20 _ q21 q22 (Transfer.Prog.rep_readType _ q19 _ _ q18) :);
        have q25 : (Rep q1 (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
          Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Subtype q24)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20)) fun (i : ShelfModel.Sample) => Matrix (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
          Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q21 i)) (q21 i)))) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q21 i)) (q21 i))) (Subtype q24)) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2
        (Subtype q24)) _ _ q23 :); have q139 : (∀ (q26 : Reidx q1) (q27 : (i : ShelfModel.Sample) → Matrix (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run i)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run i)) * q10)))
                                     (Subtype q24)), Rep q26.stage B q27 → Transfer.Need q26.stage (Transfer.charge ShelfModel.Stage.first (std Type) q35) (ifst q98 = ifst q118)) := (fun (q26 : Reidx q1)
        (q27 : (i : ShelfModel.Sample) → Matrix (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run i)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run i)) * q10))) (Subtype q24)) (q28 : Rep q26.stage B q27) =>
        have q30 : (Transfer.Tr q26.stage (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun
          (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun
          (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) => Margin (fun (x y : Grid q5 × Fin (upDy (Nat.cast (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
          ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)).snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)).snd (β := fun
          (x : PUnit.{1}) => ℕ)) * q10)) * c) (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun
          (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin
          (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (FOp D s) (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) B)) fun (i : ShelfModel.Sample) => Margin
          (K := D.K) (fun (x y : Grid q5 × Fin (upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
          ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
          ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q26.run i))) (q27 i)))) * q10))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast
          (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun
          (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun
          (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q26.run i))) (q27 i)))) * q10)) * c) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd
          (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q5 × Fin (upDy (Nat.cast (ρ.snd
          (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Grid q5 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * q10))) (Subtype q24)) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q26.run i)))
          (q27 i)))) := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Matrix (Grid q5 × Fin (upDy (Nat.cast ρ.2 * q10))) (Grid q5 × Fin (upDy (Nat.cast ρ.2 * q10))) (Subtype q24)) => Margin (fun (x y : Grid q5 × Fin
        (upDy (Nat.cast ρ.1.2 * q10))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast ρ.1.2 * q10)) * c) ρ.2) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q27 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q26)) q28) :); have q138 : (∀ (q31 : Reidx q26.stage), (∀ (i : ShelfModel.Sample), Margin (fun (x y : Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10))) => x.1 = y.1) (Nat.cast (upDy
                                                    (Nat.cast (q2 (q26.run (q31.run i))) * q10)) * c) (q27 (q31.run i))) → Transfer.Need q31.stage (Transfer.charge ShelfModel.Stage.first (std Type) q35) (ifst q98 = ifst q118)) := (fun
        (q31 : Reidx q26.stage) (q32 : ∀ (i : ShelfModel.Sample), Margin (fun (x y : Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10)) * c) (q27
        (q31.run i))) => have q37 : (Transfer.Prog.Models q31.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) fun (i : ShelfModel.Sample) => ⟨(), q8 i⟩) := (Transfer.Prog.models_push _ (fun
        (ρ : PUnit.{1}) => Type) q6 _ q7 _ q8 (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage Type (Grid q5)) :);
        have q38 : (Transfer.Prog.Models q31.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 (q26.run (q31.run i))⟩) := (Transfer.Prog.models_push _
        (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => q2 (q26.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q26) q31) :);
        have q39 : (Rep q31.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * q10))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q12) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q26.run
          (q31.run i)))).2 * q10)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q38 :);
        have q40 : (Transfer.Prog.Models q31.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast (q2 (q26.run
          (q31.run i))) * q10)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q14 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10)) (@Transfer.Prog.models_empty q31.stage) q39 :);
        have q41 : (Rep q31.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun (x : PUnit.{1}) => ℕ))) (Transfer.Prog.push PUnit.{1} (fun
          (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q26.run
          (q31.run i))) * q10))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q40 :);
        have q42 : (Transfer.Prog.Models q31.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q8 i⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q17 _ (fun (i : ShelfModel.Sample) => Fin (upDy
        (Nat.cast (q2 (q26.run (q31.run i))) * q10))) q37 q41 :); have q136 : (∀ (q33 : ShelfModel.Sample → Type), Rep q31.stage q35 q33 → Transfer.Need q31.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (fun
        (q33 : ShelfModel.Sample → Type) (q34 : Rep q31.stage q35 q33) => have q36 : (Transfer.Prog.Models q31.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) fun (i : ShelfModel.Sample) =>
                                                                            ⟨(), q33 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) q6 _ q35 _ q33 (@Transfer.Prog.models_empty q31.stage) q34 :);
        have q43 : (Transfer.Prog.Models q31.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q33 i⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q20 _ (fun (i : ShelfModel.Sample) =>
        Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10))) q36 (Transfer.Prog.rep_readType _ q19 _ _ q42) :);
        have q44 : (Rep q31.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20)) fun (i : ShelfModel.Sample) => Port (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
          Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q33 i)) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run i))) * q10)))))) (Sigma.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q33 i)) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run
          (q31.run i))) * q10)))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2) _ _ q43 :);
        have q135 : (∀ (q45 : Reidx q31.stage) (q46 : (i : ShelfModel.Sample) → Port (q33 (q45.run i)) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run
          (q45.run i)))) * q10)))), Rep q45.stage q49 q46 → Transfer.Need q45.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (fun (q45 : Reidx q31.stage) (q46 : (i : ShelfModel.Sample) → Port (q33 (q45.run i)) (Grid q5 × Fin (upDy
        (Nat.cast (q2 (q26.run (q31.run (q45.run i)))) * q10)))) (q47 : Rep q45.stage q49 q46) =>
        have q133 : (∀ (q50 : Reidx q45.stage) (q51 : (i : ShelfModel.Sample) → q33 (q45.run (q50.run i))), Rep q50.stage qi1 q51 → Transfer.Need q50.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (fun (q50 : Reidx q45.stage)
        (q51 : (i : ShelfModel.Sample) → q33 (q45.run (q50.run i))) (q52 : Rep q50.stage qi1 q51) =>
        have q131 : (∀ (q54 : Reidx q50.stage) (q55 : (i : ShelfModel.Sample) → q33 (q45.run (q50.run (q54.run i)))), Rep q54.stage qi2 q55 → Transfer.Need q54.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (fun
        (q54 : Reidx q50.stage) (q55 : (i : ShelfModel.Sample) → q33 (q45.run (q50.run (q54.run i)))) (q56 : Rep q54.stage qi2 q55) =>
        have q62 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) fun (i : ShelfModel.Sample) => ⟨(), q8 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) =>
        Type) q6 _ q7 _ q8 (@Transfer.Prog.models_empty q54.stage) (@Transfer.tr_std q54.stage Type (Grid q5)) :);
        have q63 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 (q26.run (q31.run (q45.run (q50.run
          (q54.run i)))))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) (@Transfer.Prog.models_empty q54.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q26) q31) q45) q50) q54) :);
        have q64 : (Rep q54.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * q10))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q12) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q26.run (q31.run (q45.run
          (q50.run (q54.run i))))))).2 * q10)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q63 :);
        have q65 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
          (q54.run i)))))) * q10)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q14 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))
        (@Transfer.Prog.models_empty q54.stage) q64 :); have q66 : (Rep q54.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.snd (β := fun
                                                          (x : PUnit.{1}) => ℕ))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14)) fun (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun
                                                          (x : PUnit.{1}) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
                                                          (q54.run i)))))) * q10))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q65 :);
        have q67 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q8 i⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q17 _ (fun
        (i : ShelfModel.Sample) => Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))) q62 q66 :); let q68 := (fun (i : ShelfModel.Sample) => Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run
        (q50.run (q54.run i)))))) * q10)) :); have q69 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) fun (i : ShelfModel.Sample) =>
                                                ⟨(), q68 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) q6 _ q20 _ q68 (@Transfer.Prog.models_empty q54.stage) (Transfer.Prog.rep_readType _ q19 _ _ q67) :);
        have q70 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q68 i⟩, q68 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q20 _ q68 q69 (Transfer.Prog.rep_readType _ q19 _ _ q67) :);
        have q71 : (Rep q54.stage B fun (i : ShelfModel.Sample) => q27 (q31.run (q45.run (q50.run (q54.run i))))) := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q27 q28 q31) q45) q50) q54 :);
        have q72 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q60 (HMatrix q20 q20 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
          Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20) B) fun (i : ShelfModel.Sample) => ⟨⟨⟨(), q68 i⟩, q68 i⟩, q27 (q31.run (q45.run (q50.run
          (q54.run i))))⟩) := (Transfer.Prog.models_push _ q60 (HMatrix q20 q20 (ActData.script D).K) _ B _ (fun (i : ShelfModel.Sample) => q27 (q31.run (q45.run (q50.run (q54.run i))))) q70 q71 :);
        have q73 : (Rep q54.stage q35 fun (i : ShelfModel.Sample) => q33 (q45.run (q50.run (q54.run i)))) := (Rep.reidx (Rep.reidx (Rep.reidx q34 q45) q50) q54 :);
        have q74 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) fun (i : ShelfModel.Sample) => ⟨(), q33 (q45.run (q50.run
          (q54.run i)))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) q6 _ q53 _ (fun (i : ShelfModel.Sample) => q33 (q45.run (q50.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q73 :);
        have q75 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q33 (q45.run (q50.run (q54.run i)))⟩, q68 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q20 _ q68 q74 (Transfer.Prog.rep_readType _ q19 _ _ q67) :);
        have q76 : (Rep q54.stage q49 fun (i : ShelfModel.Sample) => q46 (q50.run (q54.run i))) := (Rep.reidx (@Rep.reidx _ q48 _ q49 q46 q47 q50) q54 :);
        have q77 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.fst.snd ρ.snd) (HP q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q49) fun (i : ShelfModel.Sample) => ⟨⟨⟨(), q33 (q45.run (q50.run
          (q54.run i)))⟩, q68 i⟩, q46 (q50.run (q54.run i))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2) (HP q53 q20) _ q49 _ (fun (i : ShelfModel.Sample) => q46 (q50.run
        (q54.run i))) q75 q76 :); have q79 : (Rep q54.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
                                    (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q33 (q45.run
                                    (q50.run (q54.run i))))) (q68 i)) (q46 (q50.run (q54.run i)))).1.1.2 → (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                    (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q33
                                    (q45.run (q50.run (q54.run i))))) (q68 i)) (q46 (q50.run (q54.run i)))).1.2) (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun
                                    (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => ρ.1.1.2 → ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => Port.get ρ.2) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2) (HP q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
                                    Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q49) (Arr q53 q20) q78) fun (i : ShelfModel.Sample) => Port.get (Sigma.mk (β := fun
                                    (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)))
                                    (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q33 (q45.run (q50.run (q54.run i))))) (q68 i)) (q46 (q50.run
                                    (q54.run i)))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q53 q20 q49) _ q77 :);
        have q80 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst.snd → ρ.snd) (Arr q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q57) fun (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, q33 (q45.run (q50.run
          (q54.run i)))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, (q46 (q50.run (q54.run i))).get⟩) := (@Transfer.Prog.models_push q54.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
        (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q53) q20) q57 (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, q33 (q45.run (q50.run (q54.run i)))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩) (fun
        (i : ShelfModel.Sample) => (q46 (q50.run (q54.run i))).get) q75 q79 :); have q81 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst.snd → ρ.snd)) (fun
                                                                                  (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst.snd → ρ.snd)) => ρ.fst.fst.snd) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                                                                  (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst.snd → ρ.snd) (Arr q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                                                  (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q57) qi1) fun
                                                                                  (i : ShelfModel.Sample) => ⟨⟨⟨⟨PUnit.unit, q33 (q45.run (q50.run (q54.run i)))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
                                                                                  (q54.run i)))))) * q10))⟩, (q46 (q50.run (q54.run i))).get⟩, q51 (q54.run i)⟩) := (Transfer.Prog.models_push _ (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q53 _ qi1 _ (fun (i : ShelfModel.Sample) => q51 (q54.run i)) q80 (Rep.reidx q52 q54) :);
        have q83 : (Rep q54.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (q33 (q45.run (q50.run (q54.run i))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (Port.get (q46 (q50.run (q54.run i))))) (q51 (q54.run i))).1.1.2)
          (Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
          (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q53 q20)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q57) qi1) q20 q82) fun
          (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (q33 (q45.run (q50.run (q54.run i))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (Port.get (q46 (q50.run (q54.run i))))) (q51
          (q54.run i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst
          (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
          (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
          (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run (q50.run (q54.run i))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))))
          (Port.get (q46 (q50.run (q54.run i))))) (q51 (q54.run i))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q53 q20 q57 qi1) _ q81 :);
        have q84 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push (Sigma q60) (fun (ρ : Sigma q60) => ρ.fst.fst.snd) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q60 (HMatrix q20 q20 (ActData.script D).K)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20) B) q58) fun (i : ShelfModel.Sample) =>
          ⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, q27 (q31.run
          (q45.run (q50.run (q54.run i))))⟩, (q46 (q50.run (q54.run i))).get (q51 (q54.run i))⟩) := (@Transfer.Prog.models_push q54.stage (Sigma q60) (fun (ρ : Sigma q60) => ρ.1.1.2) q20 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) q60 (HMatrix q20 q20 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Type) q6 Transfer.Prog.empty q20) q20) B) q58 (fun (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run
        (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, q27 (q31.run (q45.run (q50.run (q54.run i))))⟩) (fun (i : ShelfModel.Sample) => (q46 (q50.run (q54.run i))).get (q51 (q54.run i))) q72 q83 :);
        have q85 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst.snd → ρ.snd)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst.snd → ρ.snd)) => ρ.fst.fst.snd) q53
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst.snd → ρ.snd) (Arr q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
          Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q53) q20) q57) qi2) fun (i : ShelfModel.Sample) => ⟨⟨⟨⟨PUnit.unit, q33 (q45.run (q50.run (q54.run i)))⟩, Grid q5 × Fin (upDy (Nat.cast (q2
          (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, (q46 (q50.run (q54.run i))).get⟩, q55 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) =>
        ρ.1.1.2) q53 _ qi2 _ q55 q80 q56 :); have q87 : (Rep q54.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                               (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                               (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                               Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run
                                               (q50.run (q54.run i))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (Port.get (q46 (q50.run (q54.run i))))) (q55 i)).1.1.2)
                                               (Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2)
                                               (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
                                               (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q53 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) =>
                                               ρ.1.2 → ρ.2) (Arr q53 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                               Type) q6 Transfer.Prog.empty q53) q20) q57) qi2) q20 q86) fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
                                               (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                               Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type)
                                               (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run (q50.run (q54.run i))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))))
                                               (Port.get (q46 (q50.run (q54.run i))))) (q55 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                               Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd
                                               (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2
                                               (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
                                               (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
                                               Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
                                               (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                               Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run (q50.run (q54.run i))))) (Grid q5 × Fin (upDy (Nat.cast
                                               (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (Port.get (q46 (q50.run (q54.run i))))) (q55 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q53 q20 q57 qi2) _ q85 :); have q88 : (Transfer.Prog.Models q54.stage (Transfer.Prog.push ((ρ : Sigma q60) × ρ.fst.fst.snd) (fun (ρ : (ρ : Sigma q60) × ρ.fst.fst.snd) => ρ.fst.fst.snd) q20 (Transfer.Prog.push
                                                      (Sigma q60) (fun (ρ : Sigma q60) => ρ.fst.fst.snd) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q60 (HMatrix q20 q20 (ActData.script D).K) (Transfer.Prog.push
                                                      ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20) B) q58) q59) fun
                                                      (i : ShelfModel.Sample) => ⟨⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run
                                                      (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, q27 (q31.run (q45.run (q50.run (q54.run i))))⟩, (q46 (q50.run (q54.run i))).get (q51 (q54.run i))⟩, (q46 (q50.run (q54.run i))).get
                                                      (q55 i)⟩) := (@Transfer.Prog.models_push q54.stage ((ρ : Sigma q60) × ρ.1.1.2) (fun (ρ : (ρ : Sigma q60) × ρ.1.1.2) => ρ.1.1.2) q20 (Transfer.Prog.push (Sigma q60) (fun
        (ρ : Sigma q60) => ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q60 (HMatrix q20 q20 (ActData.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q20) q20) B) q58) q59 (fun (i : ShelfModel.Sample) => ⟨⟨⟨⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
        (q54.run i)))))) * q10))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10))⟩, q27 (q31.run (q45.run (q50.run (q54.run i))))⟩, (q46 (q50.run (q54.run i))).get (q51 (q54.run i))⟩) (fun
        (i : ShelfModel.Sample) => (q46 (q50.run (q54.run i))).get (q55 i)) q84 q87 :); have q93 : (@Rep q54.stage (fixed (ActData.script D).K) (fun x => (ActData.script D).K) (std 0) (fun x => 0)) := (@Transfer.tr_std q54.stage
        ((ActData.script D).K) (OfNat.ofNat (nat_lit 0)) :); have q94 : (Transfer.Tr q54.stage (HMatrix.entry B q58 q59 = std (OfNat.ofNat (nat_lit 0))) fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : Sigma q60) × ρ.fst
                                                               (β := q60).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.fst (β := fun (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := q60).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
                                                               (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := q60) (Sigma.mk (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
                                                               (q54.run i)))))) * q10)))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (q27 (q31.run (q45.run (q50.run (q54.run i))))))
                                                               (Port.get (q46 (q50.run (q54.run i))) (q51 (q54.run i)))) (Port.get (q46 (q50.run (q54.run i))) (q55 i)) : (ρ : (ρ : Sigma q60) × ρ.fst (β := q60).fst (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) × ρ.fst (β := fun (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
                                                               Type).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := q60).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).1.1.2 (Sigma.mk (β := fun (ρ : (ρ : Sigma q60) × ρ.fst
                                                               (β := q60).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.fst (β := fun (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := q60).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
                                                               (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := q60) (Sigma.mk (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
                                                               (q54.run i)))))) * q10)))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (q27 (q31.run (q45.run (q50.run (q54.run i))))))
                                                               (Port.get (q46 (q50.run (q54.run i))) (q51 (q54.run i)))) (Port.get (q46 (q50.run (q54.run i))) (q55 i))).1.2 (Sigma.mk (β := fun (ρ : (ρ : Sigma q60) × ρ.fst (β := q60).fst
                                                               (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) => ρ.fst (β := fun (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).fst (β := q60).snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
                                                               (ρ : Sigma q60) => ρ.fst (β := q60).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := q60) (Sigma.mk (β := fun
                                                               (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
                                                               (q54.run i)))))) * q10)))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run i)))))) * q10)))) (q27 (q31.run (q45.run (q50.run (q54.run i))))))
                                                               (Port.get (q46 (q50.run (q54.run i))) (q51 (q54.run i)))) (Port.get (q46 (q50.run (q54.run i))) (q55 i))).2 = OfNat.ofNat (nat_lit 0)) := (Transfer.tr_eq _ _
        (HMatrix.entry B q58 q59) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q88) q93 :); have q129 : (∀ (q95 : Reidx q54.stage), (∀ (i : ShelfModel.Sample), ¬q27 (q31.run (q45.run (q50.run (q54.run (q95.run i))))) ((q46 (q50.run
                                                                                               (q54.run (q95.run i)))).get (q51 (q54.run (q95.run i)))) ((q46 (q50.run (q54.run (q95.run i)))).get (q55 (q95.run i))) = OfNat.ofNat
                                                                                               (nat_lit 0)) → Transfer.Need q95.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (fun (q95 : Reidx q54.stage)
        (q96 : ∀ (i : ShelfModel.Sample), ¬q27 (q31.run (q45.run (q50.run (q54.run (q95.run i))))) ((q46 (q50.run (q54.run (q95.run i)))).get (q51 (q54.run (q95.run i)))) ((q46 (q50.run (q54.run (q95.run i)))).get (q55
        (q95.run i))) = OfNat.ofNat (nat_lit 0)) => have q99 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) fun (i : ShelfModel.Sample) =>
                                                      ⟨(), q8 i⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => Type) q6 _ q7 _ q8 (@Transfer.Prog.models_empty q95.stage) (@Transfer.tr_std q95.stage Type (Grid q5)) :);
        have q100 : (Rep q95.stage q4 fun (i : ShelfModel.Sample) => q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q26) q31) q45) q50) q54) q95 :); have q101 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) fun (i : ShelfModel.Sample) => ⟨(), q2 (q26.run
                                                         (q31.run (q45.run (q50.run (q54.run (q95.run i))))))⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q4 _ (fun (i : ShelfModel.Sample) => q2 (q26.run (q31.run
        (q45.run (q50.run (q54.run (q95.run i))))))) (@Transfer.Prog.models_empty q95.stage) q100 :);
        have q102 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => upDy (Nat.cast ρ.2 * q10))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (fixed ℕ) q12) fun (i : ShelfModel.Sample) => upDy (Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q2 (q26.run (q31.run (q45.run
          (q50.run (q54.run (q95.run i)))))))).2 * q10)) := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q101 :);
        have q103 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14) fun (i : ShelfModel.Sample) => ⟨(), upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run
          (q54.run (q95.run i))))))) * q10)⟩) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q14 _ (fun (i : ShelfModel.Sample) => upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run
        (q95.run i))))))) * q10)) (@Transfer.Prog.models_empty q95.stage) q102 :); have q104 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => Type) (Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin
                                                                                     (ρ.snd (β := fun (x : PUnit.{1}) => ℕ))) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q14)) fun
                                                                                     (i : ShelfModel.Sample) => Fin (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (upDy (Nat.cast (q2 (q26.run
                                                                                     (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))))) := (Transfer.Prog.rep_readType _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) _ _ q103 :);
        have q105 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q8 i⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q17 _ (fun
        (i : ShelfModel.Sample) => Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))) q99 q104 :);
        have q106 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.fst.snd ρ.snd) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
          (x : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q49) fun (i : ShelfModel.Sample) => ⟨⟨⟨(), q33 (q45.run (q50.run (q54.run (q95.run i))))⟩, q19
          ⟨⟨(), q8 i⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩⟩, q46 (q50.run (q54.run (q95.run i)))⟩) := (Transfer.Prog.models_push _ (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) =>
        Port ρ.1.2 ρ.2) q48 _ q49 _ (fun (i : ShelfModel.Sample) => q46 (q50.run (q54.run (q95.run i)))) (@Transfer.Prog.models_push _ _ _ q6 _ q20 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ q35 _ _
        (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q6 _ _ _ q73 q95)) (@Transfer.Prog.rep_readType _ _ q19 _ _ q105)) (@Rep.reidx _ q48 _ q49 _ q76 q95) :);
        have q108 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type))
          (ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (q19 (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q8 i)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))))) (q46 (q50.run (q54.run
          (q95.run i))))).1.1.2 → (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (q19 (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q8 i)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))))) (q46 (q50.run (q54.run
          (q95.run i))))).1.2) (Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => ρ.1.1.2 → ρ.1.2) (fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) => Port.get ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port ρ.1.2 ρ.2) (HP q35 q20)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q49) (Arr q35 q20) q107) fun
          (i : ShelfModel.Sample) => Port.get (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Port (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type))) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) () (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (q19 (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q8 i)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))))) (q46 (q50.run (q54.run
          (q95.run i))))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q35 q20 q49) _ q106 :);
        have q109 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (x : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) fun
          (i : ShelfModel.Sample) => ⟨⟨(), q33 (q45.run (q50.run (q54.run (q95.run i))))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩) := (Transfer.Prog.models_push _ (fun
        (ρ : (_ : PUnit.{1}) × Type) => Type) q6 _ q20 _ (fun (i : ShelfModel.Sample) => Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))) (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q6 _ q35 _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q6 _ _ _ q73 q95)) (@Transfer.Prog.rep_readType _ _ q19 _ _ q105) :);
        have q110 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst.snd → ρ.snd) (Arr q35 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q97) fun (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, q33 (q45.run (q50.run (q54.run
          (q95.run i))))⟩, Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩, (q46 (q50.run (q54.run (q95.run i)))).get⟩) := (@Transfer.Prog.models_push q95.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q35 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q97 (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, q33 (q45.run (q50.run (q54.run (q95.run i))))⟩, Grid q5 × Fin (upDy (Nat.cast (q2
        (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩) (fun (i : ShelfModel.Sample) => (q46 (q50.run (q54.run (q95.run i)))).get) q109 q108 :);
        have q111 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst.snd → ρ.snd)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst.snd → ρ.snd)) => ρ.fst.fst.snd) q35
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst.snd → ρ.snd) (Arr q35 q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
          Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q97) qi1) fun (i : ShelfModel.Sample) => ⟨⟨⟨⟨PUnit.unit, q33 (q45.run (q50.run (q54.run (q95.run i))))⟩, Grid q5 × Fin (upDy
          (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩, (q46 (q50.run (q54.run (q95.run i)))).get⟩, q51 (q54.run (q95.run i))⟩) := (Transfer.Prog.models_push _ (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q35 _ qi1 _ (fun (i : ShelfModel.Sample) => q51 (q54.run (q95.run i))) q110 (Rep.reidx (Rep.reidx q52 q54) q95) :);
        have q113 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))))) (q51
          (q54.run (q95.run i)))).1.1.2) (Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun
          (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q35 q20)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q97) qi1) q20 q112) fun
          (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))))) (q51
          (q54.run (q95.run i))) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) =>
          Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
          (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
          (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run
          (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))))) (q51 (q54.run (q95.run i)))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q35 q20 q97 qi1) _ q111 :);
        have q115 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 q114 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q98) fun (i : ShelfModel.Sample) => ⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run
          (q95.run i))))))) * q10))⟩, (q46 (q50.run (q54.run (q95.run i)))).get (q51 (q54.run (q95.run i)))⟩) := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q19 q114 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q98 (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy
        (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩) (fun (i : ShelfModel.Sample) => (q46 (q50.run (q54.run (q95.run i)))).get (q51 (q54.run (q95.run i)))) q105 q113 :);
        have q117 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := q19) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5)) (Fin (upDy (Nat.cast
          (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))) (q51 (q54.run (q95.run i))))).1.1.2) (Transfer.Prog.read (Sigma q19) (fun (ρ : Sigma q19) => ρ.1.1.2)
          (fun (ρ : Sigma q19) => ρ.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 (ProdObj q7 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q98) q7 q116) fun (i : ShelfModel.Sample) => (Sigma.mk (β := q19) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk
          (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))) (q51 (q54.run
          (q95.run i))))).2.1) := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q17 q98) _ q115 :);
        have q120 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
          (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run
          (q95.run i)))))) (q55 (q95.run i))).1.1.2) (Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) =>
          ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2) (Arr q35 q20)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q35) q20) q97) qi2) q20 q119) fun
          (i : ShelfModel.Sample) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))))) (q55
          (q95.run i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) × ρ.1.1.2).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) => ρ.1.1.2) (Sigma.mk (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (q33 (q45.run (q50.run (q54.run (q95.run i)))))) (Grid q5 × Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run
          (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))))) (q55 (q95.run i))).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q35 q20 q97 qi2) _ (@Transfer.Prog.models_push _ _ _ q35 _ qi2 _ _ q110
        (@Rep.reidx _ q53 _ qi2 q55 q56 q95)) :); have q121 : (Transfer.Prog.Models q95.stage (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 q114 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                                    (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q118) fun (i : ShelfModel.Sample) =>
                                                    ⟨⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10))⟩, (q46 (q50.run (q54.run (q95.run i)))).get (q55
                                                    (q95.run i))⟩) := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q19 q114 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) =>
        Type) q6 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q118 (fun (i : ShelfModel.Sample) => ⟨⟨PUnit.unit, Grid q5⟩, Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run
        (q95.run i))))))) * q10))⟩) (fun (i : ShelfModel.Sample) => (q46 (q50.run (q54.run (q95.run i)))).get (q55 (q95.run i))) q105 q120 :);
        have q123 : (Rep q95.stage (α := fun (i : ShelfModel.Sample) => (Sigma.mk (β := q19) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5)) (Fin (upDy (Nat.cast
          (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))) (q55 (q95.run i)))).1.1.2) (Transfer.Prog.read (Sigma q19) (fun (ρ : Sigma q19) => ρ.1.1.2) (fun
          (ρ : Sigma q19) => ρ.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 (ProdObj q7 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q6 (Transfer.Prog.push PUnit.{1} (fun
          (ρ : PUnit.{1}) => Type) q6 Transfer.Prog.empty q7) q17) q118) q7 q122) fun (i : ShelfModel.Sample) => (Sigma.mk (β := q19) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (Grid q5)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))) (q55
          (q95.run i)))).2.1) := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q17 q118) _ q121 :);
        have q124 : (Transfer.Tr q95.stage (ifst q98 = ifst q118) fun (i : ShelfModel.Sample) => Eq (α := (Sigma.mk (β := q19) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit
          (Grid q5)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))) (q51 (q54.run (q95.run i))))).1.1.2) (Sigma.mk (β := q19) (Sigma.mk
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5)) (Fin (upDy (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46
          (q50.run (q54.run (q95.run i)))) (q51 (q54.run (q95.run i))))).2.1 (Sigma.mk (β := q19) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Grid q5)) (Fin (upDy
          (Nat.cast (q2 (q26.run (q31.run (q45.run (q50.run (q54.run (q95.run i))))))) * q10)))) (Port.get (q46 (q50.run (q54.run (q95.run i)))) (q55 (q95.run i)))).2.1) := (Transfer.tr_eq _ _ (ifst q98) (ifst q118) _ _ q117 q123 :);
        have q127 : (∀ (q125 : ShelfModel.Sample), ((q46 (q50.run (q54.run (q95.run q125)))).get (q51 (q54.run (q95.run q125)))).1 = ((q46 (q50.run (q54.run (q95.run q125)))).get (q55 (q95.run q125))).1) := (fun
        (q125 : ShelfModel.Sample) => have q126 : (((q46 (q50.run (q54.run (q95.run q125)))).get (q51 (q54.run (q95.run q125)))).1 = ((q46 (q50.run (q54.run (q95.run q125)))).get (q55 (q95.run q125))).1) := (q0 _ (q32 (q45.run (q50.run
        (q54.run (q95.run q125))))) _ _ _ _ (q96 q125) :); (q126 :) :); have q128 : (Transfer.Need q95.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (Transfer.doneBase q95.stage _ (Transfer.finish _ _ q124 q127) :); (q128 :) :);
        have q130 : (Transfer.Need q54.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q94) q129 :); (q130 :) :);
        have q132 : (Transfer.Need q50.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q34 q45) q50) q131 :); (q132 :) :);
        have q134 : (Transfer.Need q45.stage ShelfModel.Stage.first (ifst q98 = ifst q118)) := (Transfer.discharge _ _ _ _ _ (Rep.reidx q34 q45) q133 :); (q134 :) :); (Transfer.discharge _ _ q48 _ _ q44 q135 :) :);
        have q137 : (Transfer.Need q31.stage (Transfer.charge ShelfModel.Stage.first (std Type) q35) (ifst q98 = ifst q118)) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage (Type 1) Type) q136 :); (q137 :) :);
        (Transfer.dischargeProof _ _ _ hb _ q30 q138 :) :); (Transfer.discharge _ _ (FOp D s) _ _ q25 q139 :) :);
        have q141 : (Transfer.Need q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std Type) q35) (std ℕ) q4) (ifst q98 = ifst q118)) := (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q140 :); (q141 :)
      exact Transfer.doneClose _ _ q142); rename_i qc2 qc1 _; clear B hb hp qc2 qc1 h; intro capture B hb capture capture _ _ h)
  exact hb.shape _ _ h

private def FMat (t : u.Γ) : FOp D s :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord (Param.lvl u none) (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s none))) (Coord (Param.lvl u none) (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s none))) ↥D.K) (fun ρ =>
    J.tor (Param.lvl u none) (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s none)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (FOp D s) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       have q17 := @ActData.nf E u D
       have q18 := @ActData.gal E u D
       have q22 := fun (q1 : ShelfModel.Stage) => have q6 := (@Transfer.tr_std q1 Type (Grid (Param.lvl u none)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u none))) _
         (fun i => Grid (Param.lvl u none)) (@Transfer.Prog.models_empty q1) q6 :); have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
         (Param.jScale u s none)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u q4 s none) _ (fun i => upDy (Nat.cast (q2 i) * Param.jScale u s none)) (@Transfer.Prog.models_empty q1) q9 :);
         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Param.j u q4 s none)) _ (fun i => Fin (upDy (Nat.cast
         (q2 i) * Param.jScale u s none))) q7 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Station u q4 s none) _
         (fun i => Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Station u q4 s none) _ (fun i => Grid (Param.lvl u none) × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q15 :);
         have q19 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord (Param.lvl u none) (upDy (Nat.cast ρ.2 * Param.jScale u s none))) (Coord (Param.lvl u none) (upDy (Nat.cast ρ.2 * Param.jScale u s none))) ↥D.K)
         (fun ρ => J.tor (Param.lvl u none) (upDy (Nat.cast ρ.2 * Param.jScale u s none)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (FOp D s) (fun i => ⟨PUnit.unit, q2 i⟩) q5 q16 :);
         (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
       exact Transfer.doneClose _ _ q22))

include W in
private lemma f_short (t : u.Γ) :
    ∃ cost, ∃ L R : FOp D s, FM cost L ∧ FM cost R ∧
      short u (shaft (S.fixture none) (D.arena.iso t) (u.j D.n s none) -
        L * FMat (c.arch D.arena) t * R) := by
  obtain ⟨cost,h⟩ := (S.fixture none).endpoint c t (patchLength u)
  refine ⟨cost,?_⟩
  have hj := (W.js none).dyadic
  have hd := patchLength_dvd (W.js none) u
  (suffices q0 : ∀ (capture : ℕ), (∃ k, upDy (Nat.cast capture * Param.jScale u s none) = Nat.cast 2 ^ k) → patchLength u ∣ upDy (Nat.cast capture * Param.jScale u s none) → ∃ L R, Margin (fun x y => x.1 = y.1) (Nat.cast (upDy
     (Nat.cast capture * Param.jScale u s none)) * cost) L ∧ Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast capture * Param.jScale u s none)) * cost) R ∧ Matrix.rank (Fixture.stem (Switch.fixture S none)
     (DFunLike.coe D.arena.iso t).val (upDy (Nat.cast capture * Param.jScale u s none)) - L * (Caliber.arch c D.arena).tor (Param.lvl u none) (upDy (Nat.cast capture * Param.jScale u s none)) t * R) * patchLength u ≤ Fintype.card (Grid
     (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q9 := Param.jScale u s none
      let q13 := Param.j u q4 s none
      let q18 := patchLength u
      let q25 := Param.lvl u none
      let q26 := GermKit.U.standard Type
      let q27 := fixed (Grid q25)
      let q28 := fun (i : ShelfModel.Sample) => Grid q25
      let q34 := HFin q13
      let q36 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
      let q37 := Station u q4 s none
      let q41 := fun x => x ∈ D.K
      let q42 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2 (Subtype q41)
      let q44 := FOp D s
      let q59 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix (Grid q25 × Fin (upDy (Nat.cast ρ.2 * q9))) (Grid q25 × Fin (upDy (Nat.cast ρ.2 * q9))) (Subtype q41)
      have q61 := Param.instNeZeroNatLvl u none
      let q62 := fun (ρ : Sigma q59) => Margin (fun (x y : Grid q25 × Fin (upDy (Nat.cast ρ.1.2 * q9))) => x.1 = y.1) (Nat.cast (upDy (Nat.cast ρ.1.2 * q9)) * cost) ρ.2
      let q69 := HCoord q25 q13
      have q71 := @instHIdxProdObj._proof_1 q27 q34 (instHIdxFixedOfFintypeOfDecidableEq (Grid q25)) (instHIdxHFin q13)
      have q72 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (Grid q25) Grid.instFintype
      have q78 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q79 := @SubringClass.addSubgroupClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q78)
      have q80 := @ActData.nf E u D
      have q81 := @ActData.gal E u D
      let q82 := Switch.fixture S none
      let q83 := (DFunLike.coe D.arena.iso t).val
      let q84 := shaft q82 q83 q13
      let q85 := HMatrix q37 q37 (Subtype q41)
      let q86 := Caliber.arch c D.arena
      let q87 : (Obj.El q44) := FMat q86 t
      have q91 := @shaft._proof_1 E u _ q80 q81 D.arena _ q61 q82 q83 q13
      let q92 := HMatrix q69 q69 (Subtype q41)
      have q117 := fun (q101 : ShelfModel.Stage) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ q28 (@Transfer.Prog.models_empty q101) (@Transfer.tr_std q101 Type (Grid q25)) :);
        have q115 : (∀ (q102 : ShelfModel.Sample → ℕ), Rep q101 q4 q102 → Transfer.Need q101 ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord q25 (upDy (Nat.cast ρ.snd * q9))) (Coord q25 (upDy
          (Nat.cast ρ.snd * q9))) (Subtype q41)) (fun ρ => q86.tor q25 (upDy (Nat.cast ρ.snd * q9)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q44)) := (fun (q102 : ShelfModel.Sample → ℕ)
        (q103 : Rep q101 q4 q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q102 (@Transfer.Prog.models_empty q101) q103 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q102
        (@Transfer.Prog.models_empty q101) q103 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q9) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast
        (q102 i) * q9)) (@Transfer.Prog.models_empty q101) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q34 _ (fun i => Fin (upDy
        (Nat.cast (q102 i) * q9))) q105 q109 :); let q111 := (fun i => Grid q25 × Fin (upDy (Nat.cast (q102 i) * q9)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ q111 (@Transfer.Prog.models_empty q101)
        (Transfer.Prog.rep_readType _ q36 _ _ q110) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ q111 q112 (Transfer.Prog.rep_readType _ q36 _ _ q110) :); have q114 := (@Transfer.Prog.fits q101
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord q25 (upDy (Nat.cast ρ.2 * q9))) (Coord q25 (upDy (Nat.cast ρ.2 * q9))) (Subtype q41)) (fun ρ => q86.tor q25 (upDy (Nat.cast ρ.2 * q9)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q4) q44 (fun i => ⟨PUnit.unit, q102 i⟩) q104 (Transfer.Prog.rep_readType _ q42 _ _ q113) :); (Transfer.doneBase q101 _ q114 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type ℕ) q115 :)
      let q119 := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) => Matrix ρ.1.1.1.2 ρ.1.1.2 (Subtype q41)
      let q120 := fun (ρ : Sigma q119) => Matrix ρ.1.1.1.2 ρ.1.1.2 (Subtype q41)
      let q126 := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) => Matrix ρ.1.2 ρ.1.2 (Subtype q41)
      have q132 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q78)
      have q146 := fun (q1 : ShelfModel.Stage) => have q144 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q14 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 q9) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q13 _ _ _ q11 q12 :) :); have q15 := (Transfer.tr_ex _ _ ((fun k => q13 = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => upDy (Nat.cast
        (q2 i) * q9) = Nat.cast 2 ^ k :) (@Transfer.tr_std q1 Type ℕ) q14 :); have q143 := (fun (q16 : Reidx q1) (q17 : (∀ (i : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2 (q16.run i)) * q9) = Nat.cast 2 ^ k :)) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std q18) _ (fun i => q18) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ q18) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run i)) * q9)) q19 (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q16.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q16))) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q20 :); have q22 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid (std q18) q13) _ q21 :);
        have q142 : (∀ (q23 : Reidx q16.stage), (∀ (i : ShelfModel.Sample), q18 ∣ upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)) → Transfer.Need q23.stage ShelfModel.Stage.first (∃ x R, FM cost x ∧ FM cost R ∧ short u
          (q84 - x * q87 * R))) := (fun (q23 : Reidx q16.stage) (q24 : ∀ (i : ShelfModel.Sample), q18 ∣ upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ q28
        (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type (Grid q25)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q16.run (q23.run i)))
        (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q16) q23) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q9) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _
        (fun i => upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)) (@Transfer.Prog.models_empty q23.stage) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q34 _ (fun i => Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9))) q29 q33 :); let q38 := (fun i => Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)) :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Type) q26 _ q37 _ q38 (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_readType _ q36 _ _ q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ q38 q39
        (Transfer.Prog.rep_readType _ q36 _ _ q35) :); have q136 : (∀ (q43 : Obj.El q44) (q45 : Reidx q23.stage) (q46 : (i : ShelfModel.Sample) → Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)))
                                                         (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9))) (Subtype q41)), Rep q45.stage q43 q46 → Transfer.Tr q45.stage (∃ x, FM cost q43 ∧ FM cost x ∧ short u
                                                         (q84 - q43 * q87 * x)) fun i => ∃ y, Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)) * cost) (q46 i) ∧ Margin (fun x y =>
                                                         x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)) * cost) y ∧ Matrix.rank (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run
                                                         (q45.run i)))) * q9)) - q46 i * q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)) t * y) * q18 ≤ Fintype.card (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run
                                                         (q23.run (q45.run i)))) * q9)))) := (fun (q43 : Obj.El q44) (q45 : Reidx q23.stage) (q46 : (i : ShelfModel.Sample) → Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run
        (q45.run i)))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9))) (Subtype q41)) (q47 : Rep q45.stage q43 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ q28
        (@Transfer.Prog.models_empty q45.stage) (@Transfer.tr_std q45.stage Type (Grid q25)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9))
        (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q16) q23) q45))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q34 _ (fun i => Fin (upDy (Nat.cast (q2 (q16.run (q23.run
        (q45.run i)))) * q9))) q48 q50 :); let q52 := (fun i => Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ q52
        (@Transfer.Prog.models_empty q45.stage) (Transfer.Prog.rep_readType _ q36 _ _ q51) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ q52 q53 (Transfer.Prog.rep_readType _ q36 _ _ q51) :);
        let q88 := (q43 * q87 :); have q100 := (@HMatrix.mul._proof_1 q37 q37 q37 (Subtype q41) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q43 q87 :);
        have q133 : (∀ (q55 : Obj.El q44) (q56 : Reidx q45.stage) (q57 : (i : ShelfModel.Sample) → Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run
          (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)), Rep q56.stage (α := fun (i : ShelfModel.Sample) => Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Grid q25 × Fin (upDy
          (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)) q55 q57 → Transfer.Tr q56.stage (FM cost q43 ∧ FM cost q55 ∧ short u (q84 - q88 * q55)) fun (i : ShelfModel.Sample) => q62 (Sigma.mk (β := q59)
          (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q16.run (q23.run (q45.run (q56.run i)))))) (q46 (q56.run i))) ∧ q62 (Sigma.mk (β := q59) (Sigma.mk (β := fun (x : PUnit.{1}) => ℕ) () (q2 (q16.run (q23.run (q45.run
          (q56.run i)))))) (q57 i)) ∧ Matrix.rank (m := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := q126) (Sigma.mk
          (β := q126) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
          (q56.run i))))) * q9)))) inferInstance) (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) - HMul.hMul (α := Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
          (q56.run i))))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)) (q46 (q56.run i)) (q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
          (q56.run i))))) * q9)) t) * q57 i))))) (n := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := q126) (Sigma.mk
          (β := q126) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
          (q56.run i))))) * q9)))) inferInstance) (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) - HMul.hMul (α := Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
          (q56.run i))))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)) (q46 (q56.run i)) (q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
          (q56.run i))))) * q9)) t) * q57 i))))) (R := Subtype q41) (Sigma.snd (β := q126) (Sigma.mk (β := q126) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) =>
          Type) () (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)))) inferInstance) (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) - HMul.hMul (α := Matrix
          (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)) (q46 (q56.run i)) (q86.tor q25 (upDy
          (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) t) * q57 i))) * q18 ≤ Fintype.card (Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun
          (x : PUnit.{1}) => Type))) (Sigma.fst (β := q126) (Sigma.mk (β := q126) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () (Grid q25 × Fin (upDy
          (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)))) inferInstance) (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) - HMul.hMul (α := Matrix (Grid q25 × Fin (upDy (Nat.cast
          (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)) (q46 (q56.run i)) (q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run
          (q45.run (q56.run i))))) * q9)) t) * q57 i)))))) := (fun (q55 : Obj.El q44) (q56 : Reidx q45.stage) (q57 : (i : ShelfModel.Sample) → Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)))
        (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) (Subtype q41)) (q58 : Rep q56.stage q55 q57) => have q60 := (Transfer.Prog.models_push _ q59 q44 _ q43 _ (fun i => q46 (q56.run i))
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q16) q23) q45) q56)) (@Rep.reidx _ q44 _ q43 q46 q47 q56) :);
        have q63 := (Transfer.Prog.models_push _ q59 q44 _ q55 _ q57 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q16) q23) q45) q56)) q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ q28 (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage Type (Grid q25)) :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q16) q23) q45) q56)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))
        (@Transfer.Prog.models_empty q56.stage) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q34 _ (fun i => Fin (upDy (Nat.cast (q2 (q16.run
        (q23.run (q45.run (q56.run i))))) * q9))) q64 q67 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q69 _ (fun i => Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)))
        (@Transfer.Prog.models_empty q56.stage) (Transfer.Prog.rep_readType _ q36 _ _ q68) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ q72 _ (@Transfer.Prog.models_empty q56.stage) :); have q74 := (Transfer.Prog.models_push _
        (fun ρ => Fintype ρ.1.2) (FintObj q27) _ idxFin _ (fun i => inferInstance) q68 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q13) _ q66 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj q34) _ idxFin _ (fun i => inferInstance) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q69) _ idxFin _ (fun i => inferInstance) q70
        (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q76) :); let q89 := (q88 * q55 :); have q90 := (@HMatrix.instSubEl._proof_1 q69 q69 (Subtype q41) AddSubgroupClass.sub q84 q89 :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q69 _ (fun i => Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) q70 (Transfer.Prog.rep_readType _ q36 _ _ q68) :); have q94 := (@Transfer.Prog.models_push q56.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) q42 q92 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q69) q69) q84 (fun i =>
        ⟨⟨PUnit.unit, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩) (fun i => Fixture.stem q82 q83 (upDy
        (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))) q93 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q66) :); have q95 := (@HMatrix.mul._proof_1 q37 q37 q37
        (Subtype q41) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q88 q55 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ (fun i => Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
        (q56.run i))))) * q9))) (@Transfer.Prog.models_empty q56.stage) (Transfer.Prog.rep_readType _ q36 _ _ q68) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ (fun i => Grid q25 × Fin (upDy (Nat.cast (q2
        (q16.run (q23.run (q45.run (q56.run i))))) * q9))) q96 (Transfer.Prog.rep_readType _ q36 _ _ q68) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q37 _ (fun i => Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run
        (q23.run (q45.run (q56.run i))))) * q9))) q97 (Transfer.Prog.rep_readType _ q36 _ _ q68) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q37) _ idxFin _ (fun i => inferInstance) q98
        (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q76) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q56.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q16) q23) q45) q56)) :); have q121 := (Transfer.Prog.models_push _ q119 q85 _ q43 _ (fun i => q46 (q56.run i)) q99 (@Rep.reidx _ q44 _ q43 q46 q47 q56) :);
        have q122 := (@Transfer.Prog.models_push q56.stage (Sigma q119) q120 q85 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) q119 q85 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q37) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q26
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q37) q37) q37) idxFin) q43) q87 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, Grid q25 × Fin
        (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, inferInstance⟩, q46 (q56.run i)⟩) (fun i => q86.tor q25 (upDy (Nat.cast
        (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) t) q121 q118 :); have q123 := (@Transfer.Prog.models_push q56.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) q119 q85 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q37) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q26
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q37) q37) q37) idxFin) q88 (fun i => ⟨⟨⟨⟨PUnit.unit, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, Grid q25 × Fin (upDy
        (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, inferInstance⟩) (fun i => q46 (q56.run i) * q86.tor q25 (upDy (Nat.cast (q2
        (q16.run (q23.run (q45.run (q56.run i))))) * q9)) t) q99 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q122) :); have q124 := (Transfer.Prog.models_push _ q120 q85 _ q55 _ q57 q123 q58 :);
        have q125 := (@Transfer.Prog.models_push q56.stage (Sigma q42) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (Subtype q41)) q92 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q42 q92 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q69) q69) q84) q89 (fun i => ⟨⟨⟨PUnit.unit, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run
        (q56.run i))))) * q9))⟩, Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩, Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9))⟩) (fun i => q46
        (q56.run i) * q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) t * q57 i) q94 (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q124) :); let q127 := (q84 - q89 :);
        have q128 := (Transfer.Prog.models_push _ q126 q92 _ q127 _ (fun i => Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run (q56.run i))))) * q9)) - q46 (q56.run i) * q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run
        (q45.run (q56.run i))))) * q9)) t * q57 i) q77 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q125) :); have q129 := (Transfer.Prog.tr_readProp _ (fun (ρ : Sigma q126) => @LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _ (@Matrix.rank ρ.1.1.2 ρ.1.1.2
        (Subtype q41) ρ.1.2 _ ρ.2) q18) (@Fintype.card ρ.1.1.2 ρ.1.2)) _ _ q128 :); have q130 := (Transfer.tr_and (FM cost q55) (short u q127) _ _ (Transfer.Prog.tr_readProp _ q62 _ _ q63) q129 :); (Transfer.tr_and (FM cost q43) _ _ _
        (Transfer.Prog.tr_readProp _ q62 _ _ q60) q130 :) :); have q134 := (Transfer.Prog.rep_readType _ q42 _ _ q54 :); (@Transfer.tr_ex ((q45.stage : ShelfModel.Stage) :) ((q44 : Obj) :) (((fun i => Matrix (Grid q25 × Fin (upDy (Nat.cast
        (q2 (q16.run (q23.run (q45.run i)))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9))) (Subtype q41)) : (ShelfModel.Sample → Type)) :) (((fun R => FM cost q43 ∧ FM cost R ∧ short u
        (q84 - q88 * R)) : (Obj.El q44 → Prop)) :) (((fun i R => Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)) * cost) (q46 i) ∧ Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast
        (q2 (q16.run (q23.run (q45.run i)))) * q9)) * cost) R ∧ Matrix.rank (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)) - q46 i * q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run
        (q45.run i)))) * q9)) t * R) * q18 ≤ Fintype.card (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9)))) : ((i : ShelfModel.Sample) → Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run
        (q45.run i)))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run (q45.run i)))) * q9))) (Subtype q41) → Prop)) :) q134 q133 :) :); have q137 := (Transfer.Prog.rep_readType _ q42 _ _ q40 :); have q138 := (@Transfer.tr_ex
        ((q23.stage : ShelfModel.Stage) :) ((q44 : Obj) :) (((fun i => Matrix (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)))
        (Subtype q41)) : (ShelfModel.Sample → Type)) :) (((fun L => ∃ R, FM cost L ∧ FM cost R ∧ short u (q84 - L * q87 * R)) : (Obj.El q44 → Prop)) :) (((fun i L => ∃ R, Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q16.run
        (q23.run i))) * q9)) * cost) L ∧ Margin (fun x y => x.1 = y.1) (Nat.cast (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)) * cost) R ∧ Matrix.rank (Fixture.stem q82 q83 (upDy (Nat.cast (q2 (q16.run
        (q23.run i))) * q9)) - L * q86.tor q25 (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)) t * R) * q18 ≤ Fintype.card (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9)))) : ((i : ShelfModel.Sample) → Matrix
        (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9))) (Grid q25 × Fin (upDy (Nat.cast (q2 (q16.run (q23.run i))) * q9))) (Subtype q41) → Prop)) :) q137 q136 :); have q140 := (fun (q139 : ShelfModel.Sample) => q0 _ (q17
        (q23.run q139)) (q24 q139) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q138 q140) :) :); (Transfer.dischargeProof _ _ _ hd _ q22 q142 :) :); (Transfer.dischargeProof _ _ _ hj _ q15 q143 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q144 :)
      exact Transfer.doneClose _ _ q146); clear hj hd; intro capture hj hd)
  obtain ⟨L,R,hL,hR,hk⟩ := h _ hj hd
  refine ⟨L,R,hL,hR,(Nat.mul_le_mul_right (patchLength u) hk).trans ?_⟩
  rw [mul_right_comm,Nat.div_mul_cancel hd,card_coord]

lemma end_short (t : u.Γ) :
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      Low D.n (tiny u)
        (W.term l S none (D.arena.iso t) none -
          P * W.testF (c.arch D.arena) l (S.β none) t * Q) := by
  obtain ⟨cost,L,R,hL,hR,h⟩ := f_short W S c t
  obtain ⟨sl,tl⟩ := fm_side W l S hL
  obtain ⟨sr,tr⟩ := fm_side W l S hR
  refine ⟨_,_,sl,sr,?_⟩
  rw [← tl, ← tr, ← W.turn_testF _ l S t, ← turn_raw, ← map_mul, ← map_mul, ← map_sub]
  have rf := (W.frameF_valid (c.arch D.arena) t).good.rat
  have hp := S.site_t none t
  have r := (W.raw_rat S none hp none).sub ((sl.rat.mul rf).mul sr.rat)
  rw [show (W.frameF (c.arch D.arena) t).raw =
    mount D.script (W.station none) (FMat (c.arch D.arena) t) by
      rw [mount_apply]; change Op.inflate _ (ArchKit.torOp ..) = _
      refine congrArg (Op.inflate _) ?_
      (suffices q0 : ∀ (capture : ℕ), Eq (α := Matrix (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (Grid (Param.lvl u none) × Fin (upDy (Nat.cast capture * Param.jScale u s none))) (MonoidAlgebra
         (↥D.K) Gate)) (Matrix.map ((Caliber.arch c D.arena).tor (Param.lvl u none) (upDy (Nat.cast capture * Param.jScale u s none)) t) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) (Matrix.map ((Caliber.arch c D.arena).tor
         (Param.lvl u none) (upDy (Nat.cast capture * Param.jScale u s none)) t) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := Param.lvl u none
          let q6 := Param.j u q4 s none
          let q7 := HCoord q5 q6
          have q8 := @ActData.nf E u D
          have q9 := @ActData.gal E u D
          let q10 := Caliber.arch c D.arena
          let q11 := HMatrix q7 q7 ↥D.K
          have q12 := @ArchKit.torOp._proof_1 E u _ q8 q9 D.arena q10 q5 q6 t
          let q13 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord q5 ρ.2) (Coord q5 ρ.2) ↥D.K) (fun ρ => q10.tor q5 ρ.2 t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q6) q11 q12
          have q14 := @Op.ofMatrix._proof_1 q7 ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup q13
          let q15 := GermKit.U.standard Type
          let q21 := HFin q6
          let q26 := Station u q4 s none
          let q27 : (Obj.El (FOp D s)) := FMat q10 t
          have q28 := @Op.ofMatrix._proof_1 q26 ((ActData.script D).K) Gate ((ActData.script D).field) Gate.instGroup q27
          have q46 := fun (q29 : ShelfModel.Stage) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed (Grid q5)) _ (fun i => Grid q5) (@Transfer.Prog.models_empty q29) (@Transfer.tr_std q29 Type (Grid q5)) :);
            have q44 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q29 q4 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q30 (@Transfer.Prog.models_empty q29) q31 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s none)) _ q34 :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => upDy (Nat.cast (q30 i) * Param.jScale u s none)) (@Transfer.Prog.models_empty q29) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q21 _ (fun i => Fin (upDy (Nat.cast (q30 i) * Param.jScale u s none))) q33 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q26 _ (fun i => Grid q5 × Fin (upDy (Nat.cast (q30 i) * Param.jScale u s none))) (@Transfer.Prog.models_empty q29) q39 :);
            have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q26 _ (fun i => Grid q5 × Fin (upDy (Nat.cast (q30 i) * Param.jScale u s none))) q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q41 :); have q43 := (@Transfer.Prog.fits q29 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord q5 (upDy (Nat.cast ρ.2 * Param.jScale u s none))) (Coord q5 (upDy
            (Nat.cast ρ.2 * Param.jScale u s none))) ↥D.K) (fun ρ => q10.tor q5 (upDy (Nat.cast ρ.2 * Param.jScale u s none)) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (FOp D s) (fun i =>
            ⟨PUnit.unit, q30 i⟩) q32 q42 :); (Transfer.doneBase q29 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q44 :)
          have q56 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed (Grid q5)) _ (fun i => Grid q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q5)) :);
            have q54 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
            (dyLen._proof_1 q4 (Param.jScale u s none)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => upDy (Nat.cast (q2 i) * Param.jScale u s none)) (@Transfer.Prog.models_empty q1) q18 :);
            have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) q16 q20 :);
            have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q7 _ (fun i => Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none)))
            (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) q11 _ q13 _ (fun i => q10.tor q5 (upDy (Nat.cast (q2 i) * Param.jScale u s none)) t) q24
            (@Transfer.Prog.rep_read q1 _ _ _ _ q11 q12 _ q19) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q46) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q26 _ (fun i => Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))) (@Transfer.Prog.models_empty q1) q23 :);
            have q50 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (ActData.script D).K) (HMatrix q26 q26 (ActData.script D).K) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q15 Transfer.Prog.empty q26) q27 (fun i => ⟨PUnit.unit, Grid q5 × Fin (upDy (Nat.cast (q2 i) * Param.jScale u s none))⟩) (fun i => q10.tor q5 (upDy (Nat.cast (q2 i) * Param.jScale u s none)) t) q49 q48 :);
            have q51 := (Transfer.tr_eq _ _ (ArchKit.torOp q10 q5 q6 t) (Op.ofMatrix q27) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q25) (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q50) :); have q53 := (Transfer.finish _ _ q51 (fun
            (q52 : ShelfModel.Sample) => q0 (q2 q52)) :); (Transfer.doneBase q1 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :)
          exact Transfer.doneClose _ _ q56); intro capture); rfl,
    W.raw_center S none hp,← map_mul,← map_mul,← map_sub] at r ⊢
  exact W.turn_low l S none h r

lemma endpoint (σ : D.script.Br) (t : u.Index → u.Γ) :
    Endpoint W (c.arch D.arena) l S σ t
      (W.ride l S σ (fun i => D.arena.iso (t i)) (fun _ => none)) := by
  have hp x := S.site_t x (t x)
  refine ⟨W.eligible l S hp _ _, W.onPool l S hp _, ?_⟩
  obtain ⟨P,Q,pl,pr,h⟩ := W.end_short l S c (t none)
  let f i := W.drag l S i (t i)
  let R := run ((List.finRange u.cap).map some) f
  have r : Plain D.n W.pool R := by
    unfold R run
    rw [List.map_map]
    apply run_closed Plain.one Plain.mul
    intro i
    rw [Function.comp_apply]
    unfold f
    rw [drag_ord]
    have hi := hp (some i)
    exact ⟨(W.raw_station S _ hi).larger, W.raw_pure ..,
      W.raw_rat S _ hi _, W.raw_unit S _ _ hi⟩
  refine ⟨P,Q*R,pl,pr.mul r,?_⟩
  rw [final_drag,wheel,run_cons,drag, ← (W.shift_term ..).eq,
    (pl.pure.commute _).left_comm, ← mul_assoc _ Q, mul_assoc _ _ Q, ← sub_mul, ← mul_sub]
  exact (h.mul_left (Op.rat_gate _)).mul_right r.rat

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
