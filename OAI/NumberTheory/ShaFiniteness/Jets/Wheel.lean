-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Arch.Frame
public import OAI.NumberTheory.ShaFiniteness.Jets.Forward

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC NSA Pas Jets

variable {E : Geo} {u : Param} {M : Type}

section
variable {K : Amb} [NumberField K] [IsGalois ℚ K] {A : Arena E u K}
  (S : Switch A M)

def Switch.fixture (i : u.Index) : Fixture A (u.lvl i) :=
  ⟨u.lvl_dvd i,S.b,S.b_mem,S.b_tors,S.avoid⟩

lemma Switch.site_z (i σ) : (S.fixture i).Site (S.z i σ) :=
  ⟨S.z_mem i σ,S.avoid_z i σ⟩

lemma Switch.site_t (i t) : (S.fixture i).Site (A.iso t) :=
  (S.fixture i).site_grid (A.iso t).property

def Switch.gates (l : Layout u M) (i : u.Index) :=
  Jets.gates A l (u.lvl_dvd i) (S.β i)

end

namespace Jets

def wheel (u : Param) : List u.Index :=
  none :: ((List.finRange u.cap).map some)

namespace Workshop

variable {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena)
    (l : Layout u M) (S : Switch D.arena M)

section
variable (i : u.Index) (P : Pt) (a : Option (Arc E D.K))

def bend : D.script.R := Op.inflate (W.station i) (twist _ _ (S.gates l i))

def raw : D.script.R := Op.inflate (W.both i)
  (Op.ofMatrix (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => LeafMat (↥D.K) (Param.lvl u i) (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) (fun ρ => Fixture.forward
    (Switch.fixture S i) P a (upDy (Nat.cast (delta% ρ.2) * Param.jScale u s i)) (upDy (Nat.cast (delta% ρ.2) * (s * Param.L u ^ 2)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2))
    (HMatrix (ProdObj (Station u D.n s i) (Probe u D.n s)) (ProdObj (Station u D.n s i) (Probe u D.n s)) (ActData.script D).K) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    let q4 := D.n
                    let q19 := ProdObj (Station u q4 s i) (Probe u q4 s)
                    have q23 := @ActData.nf E u D
                    have q24 := @ActData.gal E u D
                    have q25 := Param.instNeZeroNatLvl u i
                    have q29 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i))
                      (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid (Param.lvl u i))) :); have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                      (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                      (dyLen._proof_1 q4 (Param.jScale u s i)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u q4 s i) _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i))
                      (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin
                      (Param.j u q4 s i)) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q6 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _
                      (fun ρ => Type) (GermKit.U.standard Type) _ (Station u q4 s i) _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty q1) q12 :);
                      have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.k u q4 s) _ (fun i => upDy (Nat.cast
                      (q2 i) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ (Probe u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * Param.L u ^ 2))) :) q13 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :);
                      have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast
                      (q2 i_1) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _ (fun i_1 => (Grid (Param.lvl u i) × Fin (upDy
                      (Nat.cast (q2 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * Param.L u ^ 2))) :) q20 q18 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) _ _ q21 :);
                      have q26 := (Transfer.Prog.fits _ ((fun ρ => LeafMat (↥D.K) (Param.lvl u i) (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ =>
                      Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → LeafMat (↥D.K) (Param.lvl u i) (upDy
                      (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) :)) :) _ (HMatrix q19 q19 (ActData.script D).K) _ q5 q22 :); (Transfer.doneBase q1 _ q26 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
                    exact Transfer.doneClose _ _ q29))))

def term : D.script.R :=
  Ring.inverse (W.bend l S i) * W.raw S i P a * W.bend l S i

end

def ride (σ : D.script.Br) (P : u.Index → Pt) (a : u.Index → Option (Arc E D.K)) :
    D.script.R :=
  ((wheel u).map (fun i => W.term l S i (P i) (a i))).prod *
    Op.gate ((perm D l σ)⁻¹)

def hub : D.script.Bop :=
  fun σ => W.ride l S σ (fun i => S.z i σ) (fun _ => none)

structure Routes : Prop where
  eligible (σ) : Eligible D.n l.safe (W.hub l S σ)
  onPool (σ) : OnPort W.pool (W.hub l S σ)
  clears (σ) : Clears D.n (s * u.X ^ 39) (W.hub l S σ)
  idle : S.z = 0 → ∀ σ, W.hub l S σ = Op.gate ((perm D l σ)⁻¹)
  close (σ P a) : (∀ i, (S.fixture i).Site (P i)) →
    Close W J l S (W.ride l S σ P (fun _ => none)) (W.ride l S σ P a)
  endpoint (σ t) : Endpoint W J l S σ t
    (W.ride l S σ (fun i => D.arena.iso (t i)) (fun _ => none))

end Workshop

section
variable {A : Obj.{0}} [HIdx A] {K G : Type} [Field K] [Group G]

lemma via {X Y : Op A K G} {i j g} (h : (X * Y).coeff i j g ≠ 0) :
    ∃ k g₁ g₂, X.coeff i k g₁ ≠ 0 ∧ Y.coeff k j g₂ ≠ 0 := by
  (suffices q0 : ∀ {x13 : Type}, ∀ (capture : Fintype x13), ∀ {x15 : Matrix x13 x13 (MonoidAlgebra K G)}, ∀ {x16 : Matrix x13 x13 (MonoidAlgebra K G)}, ∀ {x17 : x13}, ∀ {x18 : x13}, ∀ {x19 : G}, (@Not (@Eq K (@DFunLike.coe (G →₀ K) G
     (fun x => K) _ (@MonoidAlgebra.coeff K G _ (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13
     (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring
     (MonoidAlgebra K G) _))) x15 x16 x17 x18)) x19) 0)) → ∃ k g₁ g₂, ¬DFunLike.coe (x15 x17 k).coeff g₁ = 0 ∧ ¬DFunLike.coe (x16 k x18).coeff g₂ = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      let q4 := GermKit.U.standard Type
      let q14 := opObj A K G
      have q30 := @HMatrix.mul._proof_1 A A A (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi1 X Y
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q95 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
        (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) q8 (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q9 :); have q94 := (fun (q11 : Reidx q5.stage) (q12 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run i))) (q2 (q5.run (q11.run i))) (MonoidAlgebra K G)) (q13 : Rep q11.stage X q12) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q2 (q5.run (q11.run i))) q15 (Rep.reidx (Rep.reidx q3 q5) q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q93 := (fun
        (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q11.run (q18.run i)))) (q2 (q5.run (q11.run (q18.run i)))) (MonoidAlgebra K G)) (q20 : Rep q18.stage Y q19) => have q91 := (fun (q21 : Reidx q18.stage)
        (q22 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q18.run (q21.run i))))) (q23 : Rep q21.stage i q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) q21 :); have q90 := (fun (q25 : Reidx q21.stage)
        (q26 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q18.run (q21.run (q25.run i)))))) (q27 : Rep q25.stage j q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run (q18.run (q21.run
        (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ A _ q24 q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run (q18.run (q21.run (q25.run i)))))) q31
        (Rep.reidx q24 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run (q18.run (q21.run (q25.run i)))))) q32 (Rep.reidx q24 q25) :); have q34 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q6 q7 q11) q18) q21) q25 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q6 (q11.run (q18.run (q21.run (q25.run i))))) q33 q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix A A (MonoidAlgebra K G)) _ X _ (fun i => q12 (q18.run (q21.run (q25.run i)))) q35 (@Rep.reidx _ q14 _ X _
        (@Rep.reidx _ q14 _ X _ (@Rep.reidx _ q14 _ X q12 q13 q18) q21) q25) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix A A (MonoidAlgebra K G)) _ Y _ (fun i => q19 (q21.run
        (q25.run i))) q36 (@Rep.reidx _ q14 _ Y _ (@Rep.reidx _ q14 _ Y q19 q20 q21) q25) :); have q38 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q14
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (X * Y) (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run (q18.run (q21.run (q25.run i)))))⟩) (fun i => q12 (q18.run (q21.run (q25.run i))) * q19 (q21.run
        (q25.run i))) q31 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ i _ (fun i => q22 (q25.run i)) q38 (@Rep.reidx _ A _ i q22 q23 q25) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ j _ q26 q39 q27 :); have q88 := (fun (q28 : ShelfModel.Sample → G) (q29 : Rep q25.stage g q28) => have q41 := (Transfer.Prog.models_push _ (fun ρ => G)
        (fixed G) _ g _ q28 q40 q29 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.coeff._proof_1 A K G qi2 (X * Y) i j g) _ q41 :); have q43 := (Transfer.tr_eq _ _ (Op.coeff (X * Y) i j g) _ _ _ q42
        (@Transfer.tr_std q25.stage K 0) :); have q86 := (fun (q44 : Reidx q25.stage) (q45 : ∀ (i : ShelfModel.Sample), ¬DFunLike.coe ((q12 (q18.run (q21.run (q25.run (q44.run i)))) * q19 (q21.run (q25.run (q44.run i)))) (q22 (q25.run
        (q44.run i))) (q26 (q44.run i))).coeff (q28 (q44.run i)) = 0) => have q60 := (Rep.reidx (@Rep.reidx _ q14 _ X _ (@Rep.reidx _ q14 _ X _ (@Rep.reidx _ q14 _ X q12 q13 q18) q21) q25) q44 :); have q82 := (fun (q46 : Obj.El A)
        (q47 : Reidx q44.stage) (q48 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q18.run (q21.run (q25.run (q44.run (q47.run i)))))))) (q49 : Rep q47.stage q46 q48) => have q69 := (Rep.reidx (@Rep.reidx _ q14 _ Y _
        (@Rep.reidx _ q14 _ Y _ (@Rep.reidx _ q14 _ Y q19 q20 q21) q25) q44) q47 :); have q80 := (fun (q50 : Hy G) (q51 : Reidx q47.stage) (q52 : ShelfModel.Sample → G) (q53 : Rep q51.stage q50 q52) => have q63 := (Rep.reidx
        (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i _ (@Rep.reidx _ A _ i q22 q23 q25) q44) q47) q51 :); have q78 := (fun (q54 : Hy G) (q55 : Reidx q51.stage) (q56 : ShelfModel.Sample → G) (q57 : Rep q55.stage q54 q56) =>
        have q58 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx q24 q25) q44) q47) q51) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q11.run
        (q18.run (q21.run (q25.run (q44.run (q47.run (q51.run (q55.run i)))))))))) (@Transfer.Prog.models_empty q55.stage) q58 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q60 q47) q51) q55 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q14 _ X _ (fun i => q12 (q18.run (q21.run (q25.run (q44.run (q47.run (q51.run (q55.run i)))))))) q59 q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ i _ (fun i =>
        q22 (q25.run (q44.run (q47.run (q51.run (q55.run i)))))) q62 (Rep.reidx q63 q55) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q46 _ (fun i => q48 (q51.run (q55.run i))) q64 (@Rep.reidx _ A _ q46 _
        (@Rep.reidx _ A _ q46 q48 q49 q51) q55) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q50 _ (fun i => q52 (q55.run i)) q65 (Rep.reidx q53 q55) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Op.coeff._proof_1 A K G qi2 X i q46 q50) _ q66 :); have q68 := (Transfer.tr_eq _ _ (Op.coeff X i q46 q50) _ _ _ q67 (@Transfer.tr_std q55.stage K 0) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q14 _ Y _ (fun i => q19 (q21.run (q25.run (q44.run (q47.run (q51.run (q55.run i))))))) q59 (Rep.reidx (Rep.reidx q69 q51) q55) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ q46 _ (fun i =>
        q48 (q51.run (q55.run i))) q70 (@Rep.reidx _ A _ q46 _ (@Rep.reidx _ A _ q46 q48 q49 q51) q55) :); have q72 := (Rep.reidx (@Rep.reidx _ A _ j _ (@Rep.reidx _ A _ j _ (@Rep.reidx _ A _ j q26 q27 q44) q47) q51) q55 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ j _ (fun i => q26 (q44.run (q47.run (q51.run (q55.run i))))) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => G) (fixed G) _ q54 _ q56 q73 q57 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@Op.coeff._proof_1 A K G qi2 Y q46 j q54) _ q74 :); have q76 := (Transfer.tr_eq _ _ (Op.coeff Y q46 j q54) _ _ _ q75 (@Transfer.tr_std q55.stage K 0) :); (Transfer.tr_and _ _ _ _
        (Transfer.tr_not _ _ q68) (Transfer.tr_not _ _ q76) :) :); (Transfer.tr_ex _ _ (fun g₂ => Op.coeff X i q46 q50 ≠ 0 ∧ Op.coeff Y q46 j g₂ ≠ 0) (fun i g₂ => ¬DFunLike.coe (q12 (q18.run (q21.run (q25.run (q44.run (q47.run
        (q51.run i)))))) (q22 (q25.run (q44.run (q47.run (q51.run i))))) (q48 (q51.run i))).coeff (q52 i) = 0 ∧ ¬DFunLike.coe (q19 (q21.run (q25.run (q44.run (q47.run (q51.run i))))) (q48 (q51.run i)) (q26 (q44.run (q47.run
        (q51.run i))))).coeff g₂ = 0) (@Transfer.tr_std q51.stage Type G) q78 :) :); (Transfer.tr_ex _ _ (fun g₁ => ∃ g₂, Op.coeff X i q46 g₁ ≠ 0 ∧ Op.coeff Y q46 j g₂ ≠ 0) (fun i g₁ => ∃ g₂, ¬DFunLike.coe (q12 (q18.run (q21.run (q25.run
        (q44.run (q47.run i))))) (q22 (q25.run (q44.run (q47.run i)))) (q48 i)).coeff g₁ = 0 ∧ ¬DFunLike.coe (q19 (q21.run (q25.run (q44.run (q47.run i)))) (q48 i) (q26 (q44.run (q47.run i)))).coeff g₂ = 0)
        (@Transfer.tr_std q47.stage Type G) q80 :) :); have q83 := (Transfer.tr_ex _ _ (fun k => ∃ g₁ g₂, Op.coeff X i k g₁ ≠ 0 ∧ Op.coeff Y k j g₂ ≠ 0) (fun i k => ∃ g₁ g₂, ¬DFunLike.coe (q12 (q18.run (q21.run (q25.run (q44.run i)))) (q22
        (q25.run (q44.run i))) k).coeff g₁ = 0 ∧ ¬DFunLike.coe (q19 (q21.run (q25.run (q44.run i))) k (q26 (q44.run i))).coeff g₂ = 0) (@Rep.reidx _ q4 _ A _ (Rep.reidx q24 q25) q44) q82 :); have q85 := (Transfer.finish _ _ q83 (fun
        (q84 : ShelfModel.Sample) => q0 _ (q45 q84)) :); (Transfer.doneBase q44.stage _ q85 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q43) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q25.stage Type G) q88 :) :); (Transfer.discharge _ _ _ _ _ q24 q90 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q18) q91 :) :); (Transfer.discharge _ _ q14 _ _ q17 q93 :) :);
        (Transfer.discharge _ _ q14 _ _ q10 q94 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q97 :)
      exact Transfer.doneClose _ _ q99); rename_i qc2 _ _; clear A qc2 via X Y i j g h; intro A capture X Y i j g h)
  have ne : (X * Y) i j ≠ 0 := fun e => h (by simp [e])
  rw [Matrix.mul_apply] at ne
  obtain ⟨k,_,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have aux {x : MonoidAlgebra K G} (hx : x ≠ 0) : ∃ a, x.coeff a ≠ 0 := by
    by_contra! h0
    exact hx (by ext; simp [h0])
  obtain ⟨a,ha⟩ := aux (left_ne_zero_of_mul hne)
  obtain ⟨b,hb⟩ := aux (right_ne_zero_of_mul hne)
  exact ⟨k,a,b,ha,hb⟩

end

variable {D : ActData E u} {s : ℝ} {W : Workshop D s}

lemma Tri.mul {X Y} (hx : Tri W X) (hy : Tri W Y) : Tri W (X * Y) := by
  intro x y g h
  obtain ⟨_,_,_,h₁,h₂⟩ := via h
  exact (hx _ _ _ h₁).trans (hy _ _ _ h₂)

lemma Tri.gate (g : Gate) : Tri W (Op.gate g) := by
  intro x y a h
  rw [Op.coeff_gate] at h
  split at h
  next he => rw [he.1]
  exact (h rfl).elim

lemma plug_ne {A S : Obj.{0}} [HIdx A] {K : Type} [Field K] {p : HP S A}
    {B : HMatrix A A K} {x y g}
    (h : (Op.inflate p (Op.ofMatrix B) : Op S K Gate).coeff x y g ≠ 0) :
    B (p x) (p y) ≠ 0 := by
  have hh := Op.coeff_ne_of_inflate h
  rw [Op.coeff_ofMatrix] at hh
  split at hh
  · exact hh
  · exact (hh rfl).elim

namespace Workshop

variable (W) (l : Layout u M) (S : Switch D.arena M) (i : u.Index) {P : Pt}
  (a : Option (Arc E D.K))

lemma both_apply (x : D.S) : W.both i x = ipair (W.station i x) (W.probe x) :=
  hpPair_apply ..

lemma raw_unit (hp : (S.fixture i).Site P) : IsUnit (W.raw S i P a) := by
  apply Op.inflate_isUnit
  rw [Op.isUnit_ofMatrix,isUnit_iff_exists]
  have hj := (u.j_sized D.large W.pos i).dyadic
  (suffices q0 : ∀ (capture : ℕ), (∃ k, upDy (Nat.cast capture * Param.jScale u s i) = Nat.cast 2 ^ k) → ∃ b, Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast capture * Param.jScale u s i)) (upDy
     (Nat.cast capture * (s * Param.L u ^ 2))) * b = 1 ∧ b * Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast capture * Param.jScale u s i)) (upDy (Nat.cast capture * (s * Param.L u ^ 2))) = 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q12 := Param.j u q4 s i
      let q17 := Param.lvl u i
      let q18 := GermKit.U.standard Type
      let q19 := fixed (Grid q17)
      let q23 := HFin q12
      let q26 := Station u q4 s i
      let q30 := Param.k u q4 s
      let q33 := Probe u q4 s
      let q36 := ProdObj q26 q33
      let q41 := HMatrix q36 q36 (ActData.script D).K
      have q45 := Param.instNeZeroNatLvl u i
      have q46 := @ActData.nf E u D
      have q47 := @ActData.gal E u D
      let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      have q71 := fun (q49 : ShelfModel.Stage) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q19 _ (fun i => Grid q17) (@Transfer.Prog.models_empty q49) (@Transfer.tr_std q49 Type (Grid q17)) :); have q69 := (fun
        (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q49 q4 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q50 (@Transfer.Prog.models_empty q49) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4 _ q50 (@Transfer.Prog.models_empty q49) q51 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _
        (fun i_1 => upDy (Nat.cast (q50 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q49) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q18 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q50 i_1) * Param.jScale u s i))) q53 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q18 _ q26 _ (fun i_1 => Grid q17 × Fin (upDy (Nat.cast (q50 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty q49) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => upDy
        (Nat.cast (q50 i) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q49) (@Transfer.Prog.rep_read q49 _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q54) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q33 _ (fun i => Fin (upDy (Nat.cast (q50 i) * (s * Param.L u ^ 2))) :) q60 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _ (fun i_1 => (Grid q17 × Fin (upDy (Nat.cast (q50 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q50 i_1) * (s * Param.L u ^ 2))) :)
        (@Transfer.Prog.models_empty q49) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _ (fun i_1 => (Grid q17 × Fin (upDy (Nat.cast (q50 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast
        (q50 i_1) * (s * Param.L u ^ 2))) :) q65 q64 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) _ _ q66 :); have q68 := (Transfer.Prog.fits _ ((fun ρ => LeafMat (↥D.K) q17 (upDy
        (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy
        (Nat.cast ρ.2 * (s * Param.L u ^ 2))) : ((ρ : (_ : PUnit.{1}) × ℕ) → LeafMat (↥D.K) q17 (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2))) :)) :) _ q41 _ q52 q67 :);
        (Transfer.doneBase q49 _ q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℕ) q69 :)
      have q72 := Transfer.doneClose _ _ q71
      let q73 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => LeafMat (↥D.K) q17 (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) (fun ρ => Fixture.forward (Switch.fixture S i) P a (upDy
        (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) q48 q41 q72
      have q88 := @instHIdxProdObj._proof_1 q26 q33 instHIdxProdObj (instHIdxHFin q30)
      have q89 := @instHIdxProdObj._proof_1 q19 q23 (instHIdxFixedOfFintypeOfDecidableEq (Grid q17)) (instHIdxHFin q12)
      have q90 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (Grid q17) Grid.instFintype
      have q101 := @HMatrix.instOneElOfZero._proof_1 q36 ((ActData.script D).K) instHIdxProdObj instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q102 := @instHIdxProdObj._proof_2 q26 q33 instHIdxProdObj (instHIdxHFin q30)
      have q103 := @instHIdxProdObj._proof_2 q19 q23 (instHIdxFixedOfFintypeOfDecidableEq (Grid q17)) (instHIdxHFin q12)
      have q104 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (Grid q17) (fun a b => Subtype.instDecidableEq a b)
      have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q13 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
        (Param.jScale u s i)) _ q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q12 _ _ _ q10 q11 :) :); have q14 := (Transfer.tr_ex _ _ ((fun k => q12 = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i_1 k => upDy
        (Nat.cast (q2 i_1) * Param.jScale u s i) = Nat.cast 2 ^ k :) (@Transfer.tr_std q1 Type ℕ) q13 :); have q124 := (fun (q15 : Reidx q1) (q16 : (∀ (i_1 : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2
        (q15.run i_1)) * Param.jScale u s i) = Nat.cast 2 ^ k :)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q19 _ (fun i => Grid q17) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type
        (Grid q17)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15))) :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) q20 q22 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q26 _ (fun i_1 => Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)))
        (@Transfer.Prog.models_empty q15.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => upDy (Nat.cast (q2
        (q15.run i)) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q15.stage) q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q33 _
        (fun i => Fin (upDy (Nat.cast (q2 (q15.run i)) * (s * Param.L u ^ 2))) :) q27 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _
        (fun i_1 => (Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q15.stage) q35 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _ (fun i_1 => (Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2
        (q15.run i_1)) * (s * Param.L u ^ 2))) :) q37 q35 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) _ _ q38 :); have q119 := (fun (q40 : Obj.El q41) (q42 : Reidx q15.stage)
        (q43 : ((i_1 : ShelfModel.Sample) → Matrix ((Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * (s * Param.L u ^ 2)))) ((Grid q17 × Fin (upDy
        (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * (s * Param.L u ^ 2)))) (ActData.script D).K :)) (q44 : Rep q42.stage q40 q43) =>
        have q74 := (@HMatrix.mul._proof_1 q36 q36 q36 ((ActData.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q73 q40 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q19 _ (fun i =>
        Grid q17) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type (Grid q17)) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2 (q15.run
        (q42.run i_1))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q15) q42))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q18 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i))) q75 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q18 _ q26 _ (fun i_1 => Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i))) (@Transfer.Prog.models_empty q42.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q30 _ (fun i => upDy (Nat.cast (q2 (q15.run (q42.run i))) * (s * Param.L u ^ 2)) :) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2 :)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q15) q42))) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q33 _ (fun i => Fin (upDy (Nat.cast (q2 (q15.run (q42.run i))) * (s * Param.L u ^ 2))) :) q80 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _ (fun i_1 => (Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run
        (q42.run i_1))) * (s * Param.L u ^ 2))) :) (@Transfer.Prog.models_empty q42.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _ (fun i_1 => (Grid q17 × Fin (upDy (Nat.cast (q2 (q15.run
        (q42.run i_1))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * (s * Param.L u ^ 2))) :) q85 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q36 _ (fun i_1 => (Grid q17 × Fin (upDy
        (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * (s * Param.L u ^ 2))) :) q86 q84 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ q90 _
        (@Transfer.Prog.models_empty q42.stage) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q19) _ idxFin _ (fun i => inferInstance) q78 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
        (instHIdxHFin._proof_1 q12) _ q76 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q23) _ idxFin _ (fun i_1 => inferInstance) q92 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj q26) _ idxFin _ (fun i_1 => inferInstance) q83 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q94) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q30) _ q81 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q33) _ idxFin _ (fun i => inferInstance) q95 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q36) _ idxFin _ (fun i_1 =>
        inferInstance) q87 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q97) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActData.script D).K) q41 _ q73 _ (fun i_1 => Fixture.forward (Switch.fixture S i) P a
        (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * (s * Param.L u ^ 2))) :) q98 (@Transfer.Prog.rep_read _ _ _ _ q48 q41 q72 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q15) q42))) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (ActData.script D).K) q41 _ q40 _ q43 q99 q44 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ q104 _ (@Transfer.Prog.models_empty q42.stage) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2)
        (DecEqObj q19) _ idxDec _ (fun i => inferInstance) q78 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q12) _ q76 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2)
        (DecEqObj q23) _ idxDec _ (fun i_1 => inferInstance) q106 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q26) _ idxDec _ (fun i_1 => inferInstance) q83
        (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q30) _ q81 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q33) _ idxDec _
        (fun i => inferInstance) q109 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q36) _ idxDec _ (fun i_1 => inferInstance) q85 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q111) :);
        have q113 := (Transfer.tr_eq _ _ (q73 * q40) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q100) (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q112) :); have q114 := (@HMatrix.mul._proof_1 q36 q36 q36
        ((ActData.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q40 q73 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActData.script D).K) q41 _ q40 _ q43 q98 q44 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q15.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q15) q42) :); have q117 := (Transfer.Prog.models_push _
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActData.script D).K) q41 _ q73 _ (fun i_1 => Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run (q42.run i_1))) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run
        (q42.run i_1))) * (s * Param.L u ^ 2))) :) q115 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q116) :); have q118 := (Transfer.tr_eq _ _ (q40 * q73) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q117)
        (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q112) :); (Transfer.tr_and _ _ _ _ q113 q118 :) :); have q120 := (Transfer.tr_ex q41 _ (fun b => q73 * b = 1 ∧ b * q73 = 1) (fun i_1 b => Fixture.forward (Switch.fixture S i) P a (upDy
        (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2))) * b = 1 ∧ b * Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)) (upDy
        (Nat.cast (q2 (q15.run i_1)) * (s * Param.L u ^ 2))) = 1 :) q39 q119 :); have q122 := (fun (q121 : ShelfModel.Sample) => q0 _ (q16 q121) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q120 q122) :) :);
        (Transfer.dischargeProof _ _ _ hj _ q14 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q125 :)
      exact Transfer.doneClose _ _ q127); clear hj; intro capture hj)
  rw [← isUnit_iff_exists]
  exact hp.forward_unit a hj _

set_option maxHeartbeats 4000000 in
lemma raw_tri (hp : (S.fixture i).Site P) : Tri W (W.raw S i P a) := by
  intro x y g h
  unfold raw at h
  have he := plug_ne h
  rw [both_apply,both_apply] at he
  have hj := (u.j_sized D.large W.pos i).dyadic
  (suffices q0 : ∀ (capture : ℕ), (∃ k, upDy (Nat.cast capture * Param.jScale u s i) = Nat.cast 2 ^ k) → ∀ (capture_1 : Type) (capture_2 : Port capture_1 (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i))))
     (x : capture_1) (capture_3 : Port capture_1 (Fin (upDy (Nat.cast capture * (s * Param.L u ^ 2))))) (y : capture_1), ¬Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast capture * Param.jScale u s i)) (upDy
     (Nat.cast capture * (s * Param.L u ^ 2))) (capture_2.get x, capture_3.get x) (capture_2.get y, capture_3.get y) = 0 → (capture_3.get x).val ≤ (capture_3.get y).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q12 := Param.j u q4 s i
      let q19 := GermKit.U.standard Type
      let q20 := D.S
      let q22 := Param.lvl u i
      let q26 := HFin q12
      let q29 := Station u q4 s i
      let q35 := HP q20 q29
      let q42 := Param.k u q4 s
      let q45 := Probe u q4 s
      let q51 := HP q20 q45
      let q56 := ProdObj q29 q45
      have q57 := @ActData.nf E u D
      have q58 := @ActData.gal E u D
      have q59 := Param.instNeZeroNatLvl u i
      let q60 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      let q61 := HMatrix q56 q56 (ActData.script D).K
      have q84 := fun (q62 : ShelfModel.Stage) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ (fixed (Grid q22)) _ (fun i => Grid q22) (@Transfer.Prog.models_empty q62) (@Transfer.tr_std q62 Type (Grid q22)) :);
        have q82 := (fun (q63 : ShelfModel.Sample → ℕ) (q64 : Rep q62 q4 q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q63 (@Transfer.Prog.models_empty q62) q64 :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4 _ q63 (@Transfer.Prog.models_empty q62) q64 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q63 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q62) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q63 i_1) * Param.jScale u s i))) q66 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q29 _ (fun i_1 => Grid q22 × Fin (upDy (Nat.cast (q63 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty q62) q72 :); have q74 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => upDy (Nat.cast (q63 i) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q62) (@Transfer.Prog.rep_read q62 _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2)) _ q67) :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q45 _ (fun i => Fin (upDy (Nat.cast (q63 i) * (s * Param.L u ^ 2)))) q73 q75 :);
        have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q56 _ (fun i_1 => (Grid q22 × Fin (upDy (Nat.cast (q63 i_1) * Param.jScale u s i))) × Fin
        (upDy (Nat.cast (q63 i_1) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty q62) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q56 _ (fun i_1 => (Grid q22 × Fin (upDy (Nat.cast
        (q63 i_1) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q63 i_1) * (s * Param.L u ^ 2)))) q78 q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) _ _ q79 :);
        have q81 := (@Transfer.Prog.fits q62 ((_ : PUnit.{1}) × ℕ) (fun ρ => LeafMat (↥D.K) q22 (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) (fun ρ => Fixture.forward (Switch.fixture S i) P a (upDy
        (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) q60 q61 (fun i => ⟨PUnit.unit, q63 i⟩) q65 q80 :); (Transfer.doneBase q62 _ q81 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type ℕ) q82 :)
      have q85 := Transfer.doneClose _ _ q84
      let q86 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => LeafMat (↥D.K) q22 (upDy (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) (fun ρ => Fixture.forward (Switch.fixture S i) P a (upDy
        (Nat.cast ρ.2 * Param.jScale u s i)) (upDy (Nat.cast ρ.2 * (s * Param.L u ^ 2)))) q60 q61 q85
      let q87 := hpGet (station W i)
      let q88 := ieval q87 x
      let q89 := hpGet (probe W)
      let q90 := ieval q89 x
      let q91 := ipair q88 q90
      let q92 := ieval q87 y
      let q93 := ieval q89 y
      let q94 := ipair q92 q93
      have q95 := @HMatrix.entry._proof_1 q56 q56 ((ActData.script D).K) q86 q91 q94
      let q122 := Arr q20 q45
      have q178 := fun (q1 : ShelfModel.Stage) => have q176 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q13 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q1) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
        (Param.jScale u s i)) _ q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ (@Transfer.Prog.models_push _ _ _ _ _ q5 _ q7 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ ℕ _)) q8) :); (Transfer.tr_eq _ _ q12 _ _ _ q10 q11 :) :); have q14 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => q12 = 2 ^ k) (fun i_1 k => upDy (Nat.cast
        (q2 i_1) * Param.jScale u s i) = Nat.cast 2 ^ k) (@Transfer.tr_std q1 Type ℕ) q13 :); have q175 := (fun (q15 : Reidx q1) (q16 : ∀ (i_1 : ShelfModel.Sample), ∃ k, upDy (Nat.cast (q2
        (q15.run i_1)) * Param.jScale u s i) = Nat.cast 2 ^ k) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ (fixed (Grid q22)) _ (fun i => Grid q22) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.tr_std q15.stage Type (Grid q22)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i)) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15))) :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q15.run i_1)) * Param.jScale u s i))) q23 q25 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q173 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q15.stage q20 q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q19 _ q20 _ q17 (@Transfer.Prog.models_empty q15.stage) q18 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q29 _ (fun i_1 => Grid q22 × Fin (upDy (Nat.cast (q2
        (q15.run i_1)) * Param.jScale u s i))) q21 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q30 :); have q172 := (fun (q32 : Reidx q15.stage) (q33 : (i_1 : ShelfModel.Sample) → Port (q17 (q32.run i_1))
        (Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run i_1))) * Param.jScale u s i)))) (q34 : Rep q32.stage (station W i) q33) => have q170 := (fun (q36 : Reidx q32.stage) (q37 : (i : ShelfModel.Sample) → q17 (q32.run (q36.run i)))
        (q38 : Rep q36.stage x q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q20 _ (fun i => q17 (q32.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q18 q32) q36) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q15.run (q32.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q36) :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2)) _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => upDy (Nat.cast (q2 (q15.run (q32.run
        (q36.run i)))) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q36.stage) q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q45 _
        (fun i => Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run i)))) * (s * Param.L u ^ 2)))) q39 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q46 :); have q169 := (fun (q48 : Reidx q36.stage)
        (q49 : (i : ShelfModel.Sample) → Port (q17 (q32.run (q36.run (q48.run i)))) (Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run i))))) * (s * Param.L u ^ 2))))) (q50 : Rep q48.stage (probe W) q49) => have q52 := (Rep.reidx
        (Rep.reidx (Rep.reidx q18 q32) q36) q48 :); have q168 := (fun (q53 : Reidx q48.stage) (q54 : (i : ShelfModel.Sample) → q17 (q32.run (q36.run (q48.run (q53.run i))))) (q55 : Rep q53.stage y q54) =>
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ (fixed (Grid q22)) _ (fun i => Grid q22) (@Transfer.Prog.models_empty q53.stage) (@Transfer.tr_std q53.stage Type (Grid q22)) :);
        have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q36) q48) q53)) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q53.stage) q97 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q26 _
        (fun i_1 => Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))) q96 q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q29 _ (fun i_1 => Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i)))
        (@Transfer.Prog.models_empty q53.stage) q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q53.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q32) q36) q48) q53)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => upDy (Nat.cast (q2 (q15.run (q32.run
        (q36.run (q48.run (q53.run i)))))) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q53.stage) q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _
        (fun ρ => Type) q19 _ q45 _ (fun i => Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i)))))) * (s * Param.L u ^ 2)))) q102 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q56 _ (fun i_1 => (Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run
        (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))) (@Transfer.Prog.models_empty q53.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q56 _ (fun i_1 => (Grid q22 × Fin (upDy
        (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))) q108 q107 :);
        have q110 := (Transfer.Prog.rep_read _ _ _ _ _ q85 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q32) q36) q48) q53)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) q61 _ q86 _ (fun i_1 => Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run
        (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))) q109 q110 :); have q112 := (Transfer.Prog.models_push _
        (fun ρ => Type) q19 _ q20 _ (fun i => q17 (q32.run (q36.run (q48.run (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q52 q53) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q29 _ (fun i_1 =>
        Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))) q112 q101 :); have q114 := (Rep.reidx (@Rep.reidx _ q35 _ _ _ (@Rep.reidx _ q35 _ _ q33 q34 q36) q48) q53 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q35 _ (station W i) _ (fun i => q33 (q36.run (q48.run (q53.run i)))) q113 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q20 q29
        (station W i)) _ q115 :); have q117 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q20 q29) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q20) q29) q87 (fun i_1 => ⟨⟨PUnit.unit, q17 (q32.run (q36.run (q48.run (q53.run i_1))))⟩, Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i))⟩) (fun i_1 => (q33 (q36.run (q48.run (q53.run i_1)))).get) q113 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ x _ (fun i => q37 (q48.run (q53.run i))) q117
        (Rep.reidx (Rep.reidx q38 q48) q53) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q29 q87 x) _ q118 :); have q120 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q29) q45) q88 (fun i_1 => ⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run
        (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩) (fun i_1 => (q33 (q36.run (q48.run (q53.run i_1)))).get
        (q37 (q48.run (q53.run i_1)))) q106 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q20 q45 (probe W)) _ (@Transfer.Prog.models_push _ _ _ q51 _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q19 _ q45 _ _ q112 q105) (@Rep.reidx _ q51 _ _ q49 q50 q53)) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q45 _ (fun i => Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run
        (q48.run (q53.run i)))))) * (s * Param.L u ^ 2)))) q112 q105 :); have q124 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q122 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q20) q45) q89 (fun i => ⟨⟨PUnit.unit, q17 (q32.run (q36.run (q48.run (q53.run i))))⟩, Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run
        (q48.run (q53.run i)))))) * (s * Param.L u ^ 2)))⟩) (fun i => (q49 (q53.run i)).get) q123 q121 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ x _ (fun i => q37 (q48.run (q53.run i))) q124 (Rep.reidx
        (Rep.reidx q38 q48) q53) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q45 q89 x) _ q125 :); have q127 := (@Transfer.Prog.models_push q53.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
        ρ.1.2) q45 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q19 Transfer.Prog.empty q29) q45) q88) q90 (fun i_1 => ⟨⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q15.run (q32.run
        (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, (q33 (q36.run (q48.run (q53.run i_1)))).get (q37 (q48.run (q53.run i_1)))⟩) (fun i => (q49 (q53.run i)).get (q37 (q48.run (q53.run i)))) q120 q126 :);
        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q29 q45 q88 q90) _ q127 :); have q129 := (@Transfer.Prog.models_push q53.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K)
        (fun ρ => ρ.1.1.2) q56 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) q61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q56) q56) q86) q91 (fun i_1 => ⟨⟨⟨PUnit.unit, (Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, (Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run (q32.run
        (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩) (fun i_1 => ((q33 (q36.run (q48.run (q53.run i_1)))).get (q37 (q48.run
        (q53.run i_1))), (q49 (q53.run i_1)).get (q37 (q48.run (q53.run i_1))))) q111 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ y _ q54 q117 q55 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q20 q29 q87 y) _ q130 :); have q132 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q29) q45) q92 (fun i_1 => ⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i))⟩, Fin
        (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩) (fun i_1 => (q33 (q36.run (q48.run (q53.run i_1)))).get (q54 i_1)) q106 q131 :); have q133 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q20 _ y _ q54 q124 q55 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q45 q89 y) _ q133 :); have q135 := (@Transfer.Prog.models_push q53.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q45 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q29) q45) q92) q93 (fun i_1 => ⟨⟨⟨PUnit.unit, Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, (q33 (q36.run (q48.run (q53.run i_1)))).get (q54 i_1)⟩) (fun i => (q49
        (q53.run i)).get (q54 i)) q132 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q29 q45 q92 q93) _ q135 :); have q137 := (@Transfer.Prog.models_push q53.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q56 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActData.script D).K)
        (fun ρ => ρ.1.1.2) q56 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActData.script D).K) q61 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q56) q56) q86) q91) q94 (fun i_1 => ⟨⟨⟨⟨PUnit.unit, (Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, (Grid q22 × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run
        (q53.run i_1)))))) * Param.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run (q32.run
        (q36.run (q48.run (q53.run i_1)))))) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run i_1)))))) * (s * Param.L u ^ 2)))⟩, ((q33 (q36.run (q48.run (q53.run i_1)))).get (q37 (q48.run
        (q53.run i_1))), (q49 (q53.run i_1)).get (q37 (q48.run (q53.run i_1))))⟩) (fun i_1 => ((q33 (q36.run (q48.run (q53.run i_1)))).get (q54 i_1), (q49 (q53.run i_1)).get (q54 i_1))) q129 q136 :); have q138 := (@Transfer.tr_std q53.stage
        ((ActData.script D).K) 0 :); have q139 := (Transfer.tr_eq _ _ (HMatrix.entry q86 q91 q94) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q137) q138 :); have q166 := (fun (q140 : Reidx q53.stage)
        (q141 : ∀ (i_1 : ShelfModel.Sample), ¬Fixture.forward (Switch.fixture S i) P a (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i_1))))))) * Param.jScale u s i)) (upDy (Nat.cast (q2 (q15.run (q32.run
        (q36.run (q48.run (q53.run (q140.run i_1))))))) * (s * Param.L u ^ 2))) ((q33 (q36.run (q48.run (q53.run (q140.run i_1))))).get (q37 (q48.run (q53.run (q140.run i_1)))), (q49 (q53.run (q140.run i_1))).get (q37 (q48.run (q53.run
        (q140.run i_1))))) ((q33 (q36.run (q48.run (q53.run (q140.run i_1))))).get (q54 (q140.run i_1)), (q49 (q53.run (q140.run i_1))).get (q54 (q140.run i_1))) = 0) => have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4 _ (fun i => q2 (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i))))))) (@Transfer.Prog.models_empty q140.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q32) q36) q48) q53) q140) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * Param.L u ^ 2)) _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i =>
        upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i))))))) * (s * Param.L u ^ 2))) (@Transfer.Prog.models_empty q140.stage) q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q20 _
        (fun i => q17 (q32.run (q36.run (q48.run (q53.run (q140.run i)))))) (@Transfer.Prog.models_empty q140.stage) (@Rep.reidx _ q19 _ _ _ (Rep.reidx q52 q53) q140) :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q144 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q19 _ q45 _ (fun i => Fin (upDy (Nat.cast (q2 (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i))))))) * (s * Param.L u ^ 2)))) q145 q146 :);
        have q148 := (Rep.reidx (@Rep.reidx _ q51 _ _ q49 q50 q53) q140 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q51 _ (probe W) _ (fun i => q49 (q53.run (q140.run i))) q147 q148 :);
        have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q20 q45 (probe W)) _ q149 :); have q151 := (@Transfer.Prog.models_push q140.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q122 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q19 Transfer.Prog.empty q20) q45) q89 (fun i => ⟨⟨PUnit.unit, q17 (q32.run (q36.run (q48.run (q53.run (q140.run i)))))⟩, Fin (upDy (Nat.cast
        (q2 (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i))))))) * (s * Param.L u ^ 2)))⟩) (fun i => (q49 (q53.run (q140.run i))).get) q147 q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q20 _ x _ (fun i =>
        q37 (q48.run (q53.run (q140.run i)))) q151 (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q38 q48) q53) q140) :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q45 q89 x) _ q152 :);
        have q154 := (@Transfer.Prog.models_push q140.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q42) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q42) q90 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2
        (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i))))))) * (s * Param.L u ^ 2))⟩) (fun i => (q49 (q53.run (q140.run i))).get (q37 (q48.run (q53.run (q140.run i))))) q144 q153 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q42 q90) _ q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q90) _ (fun i => ((q49 (q53.run (q140.run i))).get (q37 (q48.run (q53.run (q140.run i))))).val)
        (@Transfer.Prog.models_empty q140.stage) q155 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q20 q45 q89 y) _ (@Transfer.Prog.models_push _ _ _ q20 _ y _ _ q151 (@Rep.reidx _ _ _ y q54 q55 q140)) :);
        have q158 := (@Transfer.Prog.models_push q140.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q42) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q42) q93 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2
        (q15.run (q32.run (q36.run (q48.run (q53.run (q140.run i))))))) * (s * Param.L u ^ 2))⟩) (fun i => (q49 (q53.run (q140.run i))).get (q54 (q140.run i))) q144 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q42 q93) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q93) _ (fun i => ((q49 (q53.run (q140.run i))).get (q54 (q140.run i))).val) q156 q159 :);
        have q161 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q160 :); have q164 := (fun (q162 : ShelfModel.Sample) => have q163 := (q16 (q32.run (q36.run (q48.run (q53.run (q140.run q162))))) :); (q0 _ q163 _ _ _ _ _
        (q141 q162) :) :); (Transfer.doneBase q140.stage _ (Transfer.finish _ _ q161 q164) :) :); (Transfer.dischargeProof _ _ _ he _ (Transfer.tr_not _ _ q139) q166 :) :); (Transfer.discharge _ _ _ _ _ q52 q168 :) :);
        (Transfer.discharge _ _ q51 _ _ q47 q169 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q18 q32) q170 :) :); (Transfer.discharge _ _ q35 _ _ q31 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage
        (Type 1) Type) q173 :) :); (Transfer.dischargeProof _ _ _ hj _ q14 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q176 :)
      exact Transfer.doneClose _ _ q178); clear x y h he hj; intro capture hj capture capture x capture y he)
  by_contra hn
  refine he (Subtype.ext ?_)
  rw [hp.forward_copy a hj _ _ _,Jet.flat_coeff]
  exact if_neg (fun h => hn h)

def hubFrame (W : Workshop D s) (i : u.Index) : Arch.Frame D (u.lvl i) where
  point := Arch.Frame.readPoint (W.station i)
  raw := 1

lemma bend_eq : W.bend l S i = (W.hubFrame i).bend (S.gates l i) :=
  (W.hubFrame i).inflate_twist _ _ rfl

lemma bend_unit : IsUnit (W.bend l S i) := by
  rw [bend_eq]
  exact Arch.Frame.bend_unit ..

lemma bend_good : (W.bend l S i).Good D.n := by
  rw [bend_eq]
  exact Arch.Frame.bend_good ..

lemma bend_inv_good : (Ring.inverse (W.bend l S i)).Good D.n := by
  rw [bend_eq,Arch.Frame.bend_inverse]
  exact Arch.Frame.bend_good ..

lemma bend_inv : Ring.inverse (W.bend l S i) =
    Op.inflate (W.station i) (twist _ _ (S.gates l i)⁻¹) := by
  rw [bend_eq,Arch.Frame.bend_inverse,(W.hubFrame i).inflate_twist _ _ rfl]

lemma bend_inv_unit : IsUnit (Ring.inverse (W.bend l S i)) := by
  rw [bend_eq,Arch.Frame.bend_inverse]
  exact Arch.Frame.bend_unit ..

lemma station_tri (X : Op _ D.K Gate) : Tri W (Op.inflate (W.station i) X) :=
  fun _ _ _ h => by rw [Op.diag_inflate (W.orth_probe i).symm h]

lemma bend_tri : Tri W (W.bend l S i) :=
  W.station_tri _ _

lemma bend_inv_tri : Tri W (Ring.inverse (W.bend l S i)) := by
  rw [bend_inv]
  exact W.station_tri _ _

lemma term_unit (hp : (S.fixture i).Site P) : IsUnit (W.term l S i P a) :=
  ((W.bend_inv_unit ..).mul (W.raw_unit _ _ _ hp)).mul (W.bend_unit ..)

lemma term_tri (hp : (S.fixture i).Site P) : Tri W (W.term l S i P a) :=
  ((W.bend_inv_tri l S i).mul (W.raw_tri _ _ _ hp)).mul (W.bend_tri l S i)

end Workshop
end Jets
end OAI.NumberTheory.ShaFiniteness
