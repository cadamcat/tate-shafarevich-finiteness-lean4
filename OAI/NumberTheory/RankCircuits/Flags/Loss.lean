-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality (Rich). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
set_option synthInstance.maxSize 1024

variable {g : Scale} {A : Arena g} {V : A.Obj}

def Convex (f : V.Pt → g.R) : Prop :=
  ∀ (X Y : V.Pt) {t : g.R}, 0 ≤ t → t ≤ 1 →
    f (X.seg Y t) ≤ (1-t)*f X + t*f Y

/-- Legal, convex, translation-invariant, submodular,
nonnegative, vanishing at zero. -/
structure Loss (V : A.Obj) where
  toFun : V.Pt → g.R
  legal_to : Legal toFun
  convex : Convex toFun
  shift (X a) : toFun (X.shift a) = toFun X
  sort (X Y) : toFun (X ⊓ Y) + toFun (X ⊔ Y) ≤ toFun X + toFun Y
  nonneg (X) : 0 ≤ toFun X
  zero : toFun 0 = 0
  penalty (J : NSA.Obj.{3}) (x : J → V.Pt) : Richly x → Penalty (fun j => toFun (x j))

namespace Loss

instance : CoeFun (Loss V) (fun _ => V.Pt → g.R) := ⟨toFun⟩

def space (A : Arena g) : Space :=
  (A.ptSpace.hom (Space.witness (internalSpace Dyn.{0}))).prod
    (gates (fun p : Σ v : A.Obj, Loss v => p.1) (penaltyClub g) (fun p x => p.2 x))

instance : Law (Loss V) (space A) where
  code L := (Law.code L.toFun, ⟨_,L⟩)
instance : AllLegal (Loss V) := ⟨fun L I => ⟨L.legal_to I,fun J _ _ => L.penalty J⟩⟩

attribute [simp] shift zero

/-- Constructor to prove legality with `legal_intro`, `apply Loss.plot`,
`dsimp only` through the map, then often `rich`. -/
theorem plot {I : Probe} {v : I → A.Obj} {l : ∀ i, Loss (v i)}
    (pl : Plot (fun i => (l i).toFun))
    (pn : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (x : ∀ j, (v (u j)).Pt),
      Richly x → Penalty (fun j => l (u j) (x j))) : Plot l :=
  ⟨pl,by rintro J _ ⟨u,rfl⟩; exact pn J u⟩

theorem penalty_toFun {I : NSA.Obj.{3}} {v : I → A.Obj} {l : ∀ i, Loss (v i)}
    (hv : Petit v) (hl : Petit l)
    {x : ∀ i, (v i).Pt} (hx : Richly x) : Penalty (fun i => l i (x i)) := by
  revert x hx
  (suffices q0 : ∀ (P : Probe) (r : Obj.El (Arr P.obj I)) (u : Obj.El (Arr I P.obj)) {x : (i : Obj.El I) → A.Pt (v (ieval r (ieval u i)))}, Richly x → Penalty fun i => (l (ieval r (ieval u i))).toFun (x i) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => trivial)
      have q4 := OnKernel.and (Petit.knotted hv) (OnKernel.and (Petit.knotted hl) q3)
      have q25 := fun (q5 : Probe) (q6 : ∃ (u : Obj.El (Arr q5.obj I)) (r : Obj.El (Arr I q5.obj)), ∀ (i : Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ l (ieval u (ieval r i)) ≍ l i ∧ True) => have q23 := (fun (q7 : Obj.El (Arr q5.obj I))
        (q8 : ∃ r, ∀ (i : Obj.El I), v (ieval q7 (ieval r i)) ≍ v i ∧ l (ieval q7 (ieval r i)) ≍ l i ∧ True) => have q21 := (fun (q9 : Obj.El (Arr I q5.obj)) (q10 : ∀ (i : Obj.El I), v (ieval q7 (ieval q9 i)) ≍ v i ∧ l (ieval q7
        (ieval q9 i)) ≍ l i ∧ True) => have q15 := (fun (q11 : (i : Obj.El I) → Loss (v (ieval q7 (ieval q9 i)))) (q12 : (i : Obj.El I) → Loss (v (ieval q7 (ieval q9 i)))) (q13 : q11 ≍ q12) => @Eq.ndrec ((i : Obj.El I) → Loss (v (ieval q7
        (ieval q9 i)))) q11 (fun l' => (∀ {x : (i : Obj.El I) → A.Pt (v (ieval q7 (ieval q9 i)))}, Richly x → Penalty fun i => (q11 i).toFun (x i)) ≍ ∀ {x : (i : Obj.El I) → A.Pt (v (ieval q7 (ieval q9 i)))}, Richly x → Penalty fun i =>
        (l' i).toFun (x i)) (@HEq.refl Prop _) q12 (eq_of_heq q13) :); have q17 := (hoistAux (fun (q16 : Obj.El I) => And.left (q10 q16)) :); have q19 := (fun (q18 : Obj.El I) => And.left (And.right (q10 q18)) :); have q20 := (@Eq.ndrec
        (Obj.El I → A.Obj) (fun i => v (ieval q7 (ieval q9 i))) (fun v' => ∀ (l : (i : Obj.El I) → Loss (v (ieval q7 (ieval q9 i)))) (l' : (i : Obj.El I) → Loss (v' i)), l ≍ l' → (∀ {x : (i : Obj.El I) → A.Pt (v (ieval q7
        (ieval q9 i)))}, Richly x → Penalty fun i => (l i).toFun (x i)) ≍ ∀ {x : (i : Obj.El I) → A.Pt (v' i)}, Richly x → Penalty fun i => (l' i).toFun (x i)) q15 v (eq_of_heq q17) (fun i => l (ieval q7 (ieval q9 i))) l (hoistAux q19) :);
        (@Eq.mp _ _ (eq_of_heq q20) (@q0 q5 q7 q9) :) :); have q22 := (@Exists.casesOn _ _ (fun x => ∀ {x : (i : Obj.El I) → A.Pt (v i)}, Richly x → Penalty fun i => (l i).toFun (x i)) q8 q21 :); (@q22 :) :);
        have q24 := (@Exists.casesOn _ _ (fun x => ∀ {x : (i : Obj.El I) → A.Pt (v i)}, Richly x → Penalty fun i => (l i).toFun (x i)) q6 q23 :); (@q24 :)
      have q26 := @Exists.casesOn _ _ (fun x => ∀ {x : (i : Obj.El I) → A.Pt (v i)}, Richly x → Penalty fun i => (l i).toFun (x i)) (OnKernel.factor q4) q25
      exact @q26); intro P r u)
  intro x
  exact (show Plot (fun p => l (r p)) by (set_option backward.isDefEq.respectTransparency false in
                                          have q1 := Plot.app (@legal_ieval_const P.obj I r P) (plot_id P)
                                          exact Plot.app (Petit.legal hl P) q1)).2 I u (by (set_option backward.isDefEq.respectTransparency false in
                                                                                            have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) =>
                                                                                              have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                              have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                                                              (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun
                                                                                              (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage u q10) =>
                                                                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i))
                                                                                              (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                              (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                              ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → q2 (q9.run
                                                                                              (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : Obj.El I) (q20 : Reidx q16.stage)
                                                                                              (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _
                                                                                              (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage)
                                                                                              (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                              (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q20) :);
                                                                                              have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ u _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                                                              (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :);
                                                                                              have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj u q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                              ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24 (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _
                                                                                              (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I P.obj q15 q19) _ q29 :);
                                                                                              (Transfer.tr_eq _ _ (ieval u q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval u i = ieval q15 i) (fun i i_1 => q10
                                                                                              (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2
                                                                                              (q9.run i) → q4 (q9.run i)) (fun g => ∀ (i : Obj.El I), ieval u i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :);
                                                                                              have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2 (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _
                                                                                              (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I P.obj) _ _ q8 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                              (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
                                                                                            exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) x

theorem legal_toFun : Legal (@toFun _ A) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Loss (x i)), Plot x_1 → Plot fun i => (x_1 i).toFun from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I v _hv f hf => (?_ : Plot fun i => (f i).toFun)
  exact hf.1

@[ext] theorem ext {L M : Loss V} (h : ∀ X, L X = M X) : L = M := by
  cases L; cases M; congr; exact funext h

variable (L M : Loss V)

@[simp] theorem const (a : g.R) : L (V.const a) = 0 := by simpa using L.shift 0 a

theorem clip (X : V.Pt) (a : g.R) : L (X.clip a) ≤ L X := by
  have h := L.sort X (V.const (-a))
  have k := L.sort (X ⊔ V.const (-a)) (V.const a)
  rw [const] at h k
  unfold Pt.clip
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := X ⊔ Obj.const V (-a)
   let q3 := L.toFun (q2 ⊓ Obj.const V a)
   have q4 := @Scale.instIsStrictOrderedRingR g
   let q5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   let q7 := L.toFun (q2 ⊔ Obj.const V a)
   let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q7) q6 (@Cash.Proof.azr (Scale.R g) q5 q9)
   have q11 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.ge _ _ _ q10 (@nonneg g A V L (q2 ⊔ Obj.const V a))
   let q12 := Cash.Proof.pre (L.toFun X) 1 Cash.Proof.eps
   have q13 := @Cash.Proof.cLeaf (Scale.R g) q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (L.toFun X)) q13
   let q15 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) q14 (@Cash.Proof.aj (Scale.R g) q5 q16 q17)
   let q20 := X ⊓ Obj.const V (-a)
   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q6 (@Cash.Proof.azr _ _ _)) (@nonneg g A V L q20)
   let q22 := Cash.Proof.pre (L.toFun q20) 1 Cash.Proof.eps
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q24 := @Cash.Proof.aj (Scale.R g) q5 q16 (Cash.Proof.node q17 q23)
   have q25 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q5 q23 q17) q24
   have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (L.toFun q2)) (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azr _ _ _)
   have q27 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 q3) (@Cash.Proof.normAtom (Scale.R g) q5 q7) (@Cash.Proof.ajs (Scale.R g) q5 q16 q9)
   have q28 := @Cash.Proof.cLeaf (Scale.R g) q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf (Scale.R g) q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   have q32 := @Cash.Proof.both (Scale.R g) _ q9 q16 q30 q31 Cash.Proof.z Cash.Proof.z Cash.Proof.z q28 q29 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   let q33 := Cash.Proof.pre (L.toFun q2) 1 Cash.Proof.eps
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
   let q35 := Cash.Proof.node q30 q31
   have q36 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q27 q32) (@Cash.Proof.ajs (Scale.R g) q5 q34 q35)
   have q37 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 k
   have q38 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q5 (L.toFun X)) (@Cash.Proof.normZero (Scale.R g) q5) (@Cash.Proof.azr _ _ _)
   have q39 := @Cash.Proof.normAtom (Scale.R g) q5 (L.toFun q20)
   have q40 := Cash.Proof.normAdd _ _ _ _ _ q39 (@Cash.Proof.normAtom (Scale.R g) q5 (L.toFun q2)) (@Cash.Proof.ajs (Scale.R g) q5 q23 q34)
   have q41 := @Cash.Proof.cLeaf (Scale.R g) q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf (Scale.R g) q5 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
   have q45 := @Cash.Proof.both (Scale.R g) _ q34 q23 q43 q44 Cash.Proof.z Cash.Proof.z Cash.Proof.z q41 q42 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q47 := @Cash.Proof.aj (Scale.R g) q5 q46 (Cash.Proof.node q43 q44)
   have q48 := Cash.Proof.normSub _ _ _ _ _ q38 (Cash.Proof.normNeg _ _ _ q40 q45) q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 h
   have q50 := @Cash.Proof.right0 (Scale.R g) _ q43 q44 q34 Cash.Proof.z q44 q41 (@Cash.Proof.azl (Scale.R g) q5 q44)
   have q51 := @Cash.Proof.right1 (Scale.R g) _ q46 (Cash.Proof.node q43 q44) q34 q44 (Cash.Proof.node q46 q44) q50 (@Cash.Proof.aj (Scale.R g) q5 q46 q44)
   have q52 := @Cash.Proof.aj (Scale.R g) q5 q35 (Cash.Proof.node q46 q44)
   have q53 := Cash.Proof.hadd _ _ _ _ _ q37 q49 (Cash.Proof.left1 _ _ _ _ _ q51 q52)
   have q56 := fun (q1 : ¬q3 ≤ L.toFun X) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :); have q54 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hadd _ _ _ _ _ q21 q19 q25) q53 (@Cash.Proof.both _ _ q16 _ q35 _ q30 _ q30 (@Cash.Proof.right1 _ _ q30 q31 q16 _ q30 q29 (@Cash.Proof.azr _ _ q30)) (@Cash.Proof.both _ _ q17 q23 q46 q44 _ _ _
     (@Cash.Proof.cLeaf _ _ q12 _ _ rfl) q42 (@Cash.Proof.azl (Scale.R g) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ q30)) :); have q55 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q54 q28 :); (Cash.Proof.hfalse q55 :)
   exact Classical.byContradiction q56)

theorem sort_shifted (X Y : V.Pt) (a : g.R) :
    L (X ⊓ Y.shift a) + L (X.shift (-a) ⊔ Y) ≤ L X + L Y := by
  rw [← L.shift (_ ⊔ _) a,show (X.shift (-a) ⊔ Y).shift a = X ⊔ Y.shift a by (suffices q0 : ∀ (x y : Scale.R g), max (x + -a) y + a = max x (y + a) from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 have q1 := @Joint.rep_X g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair X Y (Pt.joint X Y)
                                                                                 have q2 := @Joint.rep_Y g (A.Pt V) (A.lattice V) (A.add V) (A.smul V) (Obj.mass V) (Obj.const V) Pt.pair X Y (Pt.joint X Y)
                                                                                 have q3 := Joint.rep_shift _ a (Joint.rep_sup _ (Joint.rep_shift _ (-a) q1) q2)
                                                                                 have q4 := Joint.rep_eq _ q3 (Joint.rep_sup _ q1 (Joint.rep_shift _ a q2))
                                                                                 have q7 := fun (q5 : Scale.R g) (q6 : Scale.R g) => q0 q5 q6
                                                                                 exact Iff.mpr q4 (@Joint.last _ A V X Y (Pt.joint X Y) _ q7)); intro _ _); 
                                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                                        rename_i qi1 qi2
                                                                                        let q2 := qi1 + -a
                                                                                        let q3 := max q2 qi2
                                                                                        let q4 := q3 + a
                                                                                        let q5 := max qi1 (qi2 + a)
                                                                                        have q7 := @Scale.instIsStrictOrderedRingR g
                                                                                        let q8 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                                                                                        have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) (@Cash.Proof.normAtom (Scale.R g) q8 a) (@Cash.Proof.ajs _ _ _ _)
                                                                                        let q10 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                        have q11 := @Cash.Proof.cLeaf (Scale.R g) q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                                                        have q13 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q14 := Cash.Proof.both _ _ _ _ _ _ _ q11 q13 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                        let q15 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                                        let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                                                                                        have q17 := @Cash.Proof.aj (Scale.R g) q8 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                                                                        let q18 := Cash.Proof.node q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                                                                        let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                                                        have q20 := Cash.Proof.right0 _ _ _ _ _ q17 (@Cash.Proof.aj (Scale.R g) q8 q18 q19)
                                                                                        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (Cash.Proof.normNeg _ _ _ q9 q14) q20
                                                                                        have q22 := fun (q6 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q5) => Cash.Proof.certify _ _ _ _ q21 q6
                                                                                        have q24 := @Cash.Proof.cLeaf (Scale.R g) q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) q24
                                                                                        let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                                        let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
                                                                                        let q28 := Cash.Proof.node q27 q26
                                                                                        let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                                        have q30 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q8 q26 q27) (@Cash.Proof.aj (Scale.R g) q8 q28 q29)
                                                                                        have q32 := fun (q23 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q4) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q25 q30) q23
                                                                                        have q34 := And.right (@Cash.Rules.max_rule (Scale.R g) q8 q2 qi2)
                                                                                        have q35 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) q35
                                                                                        have q37 := @Cash.Proof.aj (Scale.R g) q8 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps))
                                                                                        have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q36 q37
                                                                                        have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (And.left q34)
                                                                                        have q42 := fun (q40 : max qi1 (qi2 + a) = qi1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi1 q5 _ q27 _
                                                                                          (@Cash.Proof.normAtom _ _ qi1) q25 (@Cash.Proof.ajs _ _ _ q27)) q40
                                                                                        have q45 := fun (q43 : max qi1 (qi2 + a) = qi2 + a) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ q5 _ q27 _
                                                                                          (@Cash.Proof.normAdd _ _ qi2 a _ q26 _ (@Cash.Proof.normAtom (Scale.R g) q8 qi2) (@Cash.Proof.normAtom (Scale.R g) q8 a)
                                                                                          (@Cash.Proof.ajs _ _ _ q26)) q25 (@Cash.Proof.left0 _ _ q26 _ q27 q28 _ (@Cash.Proof.ajs (Scale.R g) q8 q26 q27) (@Cash.Proof.aj _ _ q28 _))) q43
                                                                                        have q46 := @Cash.Rules.max_rule (Scale.R g) q8 qi1 (qi2 + a)
                                                                                        have q48 := @Cash.Proof.cLeaf (Scale.R g) q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q49 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                        have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                        have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi1 _ _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ a q26 _
                                                                                          (@Cash.Proof.normAtom (Scale.R g) q8 a) q11) (@Cash.Proof.ajs _ _ _ _)) q50
                                                                                        have q52 := @Cash.Proof.aj (Scale.R g) q8 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps))
                                                                                        have q53 := @Cash.Proof.aj (Scale.R g) q8 q26 (Cash.Proof.node q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)))
                                                                                        have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q3) q51 (Cash.Proof.right1 _ _ _ _ _ q52 q53)
                                                                                        have q55 := And.left (@Cash.Rules.max_rule (Scale.R g) q8 q2 qi2)
                                                                                        have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 q55
                                                                                        have q58 := @Cash.Proof.cLeaf (Scale.R g) q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q59 := Cash.Proof.both _ _ _ _ _ _ _ q58 q49 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                        have q64 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q65 := Cash.Proof.both _ _ _ _ _ _ _ q13 q64 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                        have q67 := fun (q33 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q18 q19)) => have q57 := (Cash.Proof.hadd _ _ _ _ _ q33 q56
                                                                                          (@Cash.Proof.both _ _ q18 q19 q26 _ q16 _ _ (@Cash.Proof.left1 _ _ q16 _ q26 _ q16 q48 (@Cash.Proof.azr _ _ q16))
                                                                                          (@Cash.Proof.right0 _ _ q29 _ q19 _ _ (@Cash.Proof.cLeaf _ _ q12 _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q16 _)) :); have q61 := (fun
                                                                                          (q47 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)))) =>
                                                                                          have q60 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q57 q59 :); (Cash.Proof.hfalse q60 :) :); have q62 := (Or.resolve_left (Or.imp q42 q45
                                                                                          (And.right (And.right q46))) q61 :); have q63 := (Cash.Proof.hadd _ _ _ _ _ q33 q62 (@Cash.Proof.both _ _ q18 q19 q28 _ _ _ _
                                                                                          (@Cash.Proof.both _ _ q16 _ q27 q26 _ _ _ q24 q48 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) (@Cash.Proof.aj _ _ q19 _)
                                                                                          (@Cash.Proof.azl _ _ _)) :); have q66 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q63 q65 :); (Cash.Proof.hfalse q66 :)
                                                                                        have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 qi1 q16 _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5)
                                                                                          (@Cash.Proof.normNeg _ _ qi1 _ _ (@Cash.Proof.normAtom _ _ qi1) q49) (@Cash.Proof.aj _ _ q16 _)) (And.left q46)
                                                                                        have q72 := fun (q70 : max q2 qi2 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q19 _
                                                                                          (@Cash.Proof.normAdd _ _ qi1 _ _ _ _ (@Cash.Proof.normAtom _ _ qi1) (@Cash.Proof.normNeg _ _ a q26 _ (@Cash.Proof.normAtom (Scale.R g) q8 a) q11)
                                                                                          (@Cash.Proof.ajs _ _ _ _)) (@Cash.Proof.normNeg _ _ q3 q29 q19 (@Cash.Proof.normAtom (Scale.R g) q8 q3) q13) (@Cash.Proof.left1 _ _ _ _ q19 _ _
                                                                                          (@Cash.Proof.ajs _ _ _ q19) (@Cash.Proof.aj _ _ _ _))) q70
                                                                                        have q75 := fun (q73 : max q2 qi2 = qi2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ qi2 q3 _ q19 _ (@Cash.Proof.normAtom
                                                                                          (Scale.R g) q8 qi2) (@Cash.Proof.normNeg _ _ q3 q29 q19 (@Cash.Proof.normAtom (Scale.R g) q8 q3) q13) (@Cash.Proof.ajs _ _ _ q19)) q73
                                                                                        have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q8 q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ qi2 a _ q26 _
                                                                                          (@Cash.Proof.normAtom (Scale.R g) q8 qi2) (@Cash.Proof.normAtom (Scale.R g) q8 a) (@Cash.Proof.ajs _ _ _ q26))
                                                                                          (@Cash.Proof.both _ _ q26 _ _ _ _ _ _ q11 q35 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z))) (@Cash.Proof.right0 _ _ _ _ q16 q18 _ q17
                                                                                          (@Cash.Proof.aj _ _ q18 _))
                                                                                        have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 (And.left (And.right q46))
                                                                                        have q80 := @Cash.Proof.cLeaf (Scale.R g) q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q81 := Cash.Proof.both _ _ _ _ _ _ _ q80 q35 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                        have q86 := @Cash.Proof.cLeaf (Scale.R g) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                        have q87 := Cash.Proof.both _ _ _ _ _ _ _ q24 q86 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)
                                                                                        have q89 := fun (q68 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q28 q29)) => have q79 := (Cash.Proof.hadd _ _ _ _ _ q68 q78
                                                                                          (@Cash.Proof.both _ _ q28 q29 q18 _ _ _ _ (@Cash.Proof.both _ _ q27 q26 q16 _ _ _ _ q58 q11 (@Cash.Proof.azl (Scale.R g) q8 Cash.Proof.z)) q37
                                                                                          (@Cash.Proof.azl _ _ _)) :); have q83 := (fun (q76 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q19 (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                          (Cash.Proof.pre qi2 1 Cash.Proof.eps)))) => have q82 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q76 q79 q81 :); (Cash.Proof.hfalse q82 :) :);
                                                                                          have q84 := (Or.resolve_right (Or.imp q72 q75 (And.right q34)) q83 :); have q85 := (Cash.Proof.hadd _ _ _ _ _ q68 q84
                                                                                          (@Cash.Proof.both _ _ q28 q29 _ _ q27 _ _ (@Cash.Proof.left1 _ _ q27 q26 _ _ q27 q11 (@Cash.Proof.azr _ _ q27))
                                                                                          (@Cash.Proof.right0 _ _ q19 _ q29 _ _ q13 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q27 _)) :);
                                                                                          have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q85 q87 :); (Cash.Proof.hfalse q88 :)
                                                                                        have q91 := fun (q1 : ¬q4 = q5) => Or.elim (Or.imp q22 q32 (Cash.Proof.neCases _ _ _ q1)) q67 q89
                                                                                        exact Classical.byContradiction q91)]
  simpa using L.sort X (Y.shift a)

/-! ## Operations -/

def nil (V : A.Obj) : Loss V :=
  ⟨fun _ => 0, by exact fun I => plot_fun fun J r x a => legal_auto 0 J, fun _ _ _ _ => by simp, fun _ _ => rfl, fun _ _ => le_rfl,
   fun _ => le_rfl, rfl, by (set_option backward.isDefEq.respectTransparency false in
                             exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => TwoWay.penalty (@TwoWay.const g q1 0))⟩

def plus : Loss V where
  toFun X := L X + M X
  legal_to := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (legal_toFun J) (legal_auto V J)) (legal_auto L J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (legal_toFun J)
    (legal_auto V J)) (legal_auto M J)) ‹Plot x›)
  penalty := by (set_option backward.isDefEq.respectTransparency false in
                 exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => have q11 := (fun (q4 : Probe) => have q9 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El q1) (q8 : Plot q7) =>
                   @legal_auto _ _ _ (@allObj g A) V q5 :); (@plot_fun q4 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => V) q9 :) :);
                   have q19 := (fun (q12 : Probe) => have q17 := (fun (q13 : Probe) (q14 : Obj.El (Arr q13.obj q12.obj)) (q15 : Obj.El q13.obj → Obj.El q1) (q16 : Plot q15) => @legal_auto _ _ _ (@instAllLegal g A V) L q13 :); (@plot_fun q12
                   (fun i => Obj.El q1) (fun i x => Loss V) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => L) q17 :) :); have q20 := (Petit.of_knotted (@Knotted.const q1
                   (Loss V) L) q19 :); have q21 := (penalty_toFun (Petit.of_knotted (@Knotted.const q1 A.Obj V) q11) q20 q3 :); have q29 := (fun (q22 : Probe) => have q27 := (fun (q23 : Probe) (q24 : Obj.El (Arr q23.obj q22.obj))
                   (q25 : Obj.El q23.obj → Obj.El q1) (q26 : Plot q25) => @legal_auto _ _ _ (@instAllLegal g A V) M q23 :); (@plot_fun q22 (fun i => Obj.El q1) (fun i x => Loss V) (internalSpace Dyn) (space A) (fun i =>
                   instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => M) q27 :) :); have q30 := (Petit.of_knotted (@Knotted.const q1 (Loss V) M) q29 :); have q31 := (penalty_toFun (Petit.of_knotted
                   (@Knotted.const q1 A.Obj V) q11) q30 q3 :); (Penalty.add q21 q31 :))
  convex X Y _ p q := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1
                          let qq2 := Pt.seg X Y qqi1
                          have qq3 := @Scale.instIsStrictOrderedRingR g
                          let qq4 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq3 }
                          let qq5 := Cash.Proof.pre (L.toFun X) 1 Cash.Proof.eps
                          have qq6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq4 qq5) rfl
                          have qq7 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq4 qq5)
                          have qq8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq7 rfl
                          have qq9 := Cash.Proof.mulL _ _ _ _ _ _ qq6 qq8 (@Cash.Proof.aj _ _ _ _)
                          have qq10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qqi1 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ qqi1 _ _ (@Cash.Proof.normAtom _ _ qqi1) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                            (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) qq4 (L.toFun X)) qq9
                          have qq11 := @Cash.Proof.epsL (Scale.R g) qq4 (Cash.Proof.pre (L.toFun Y) 1 Cash.Proof.eps)
                          have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qqi1 _ _ _ 1 qq11) rfl
                          have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qqi1) (@Cash.Proof.normAtom (Scale.R g) qq4 (L.toFun Y)) qq12
                          have qq14 := Cash.Proof.normAdd _ _ _ _ _ qq10 qq13 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                          have qq15 := @Cash.Proof.normAtom (Scale.R g) qq4 (L.toFun qq2)
                          let qq16 := Cash.Proof.pre (L.toFun qq2) 1 Cash.Proof.eps
                          have qq17 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let qq18 := Cash.Proof.pre qqi1 1 (Cash.Proof.pre (L.toFun Y) 1 Cash.Proof.eps)
                          let qq19 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq18)
                          let qq20 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
                          let qq21 := Cash.Proof.pre qqi1 1 qq5
                          let qq22 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq21
                          have qq23 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node qq20 qq19) qq22
                          have qq24 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) qq4 qq19 qq20) qq23
                          have qq25 := Cash.Proof.normSub _ _ _ _ _ qq14 (Cash.Proof.normNeg _ _ _ qq15 qq17) qq24
                          have qq26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq25 (@convex _ A V L X Y _ p q)
                          let qq27 := Cash.Proof.pre (M.toFun X) 1 Cash.Proof.eps
                          have qq28 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq4 qq27)
                          have qq29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq28 rfl
                          have qq30 := Cash.Proof.mulR _ _ _ _ _ _ qq29 qq8 (@Cash.Proof.ajs _ _ _ qq22)
                          have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq4 qq27) rfl
                          have qq32 := Cash.Proof.mulR _ _ _ _ _ _ qq31 qq6 (@Cash.Proof.aj _ _ _ _)
                          let qq33 := Cash.Proof.pre qqi1 1 qq27
                          let qq34 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq33
                          have qq35 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5)) (Cash.Proof.node qq22 qq34)
                          have qq36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qqi1 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ qqi1 _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qqi1)
                            (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 (L.toFun X)) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ _ _))
                            (Cash.Proof.mulL _ _ _ _ _ _ qq32 qq30 qq35)
                          have qq37 := @Cash.Proof.epsL (Scale.R g) qq4 (Cash.Proof.pre (M.toFun Y) 1 Cash.Proof.eps)
                          have qq38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qqi1 _ _ _ 1 qq37) rfl
                          have qq39 := Cash.Proof.mulR _ _ _ _ _ _ qq12 qq38 (@Cash.Proof.aj _ _ _ _)
                          have qq40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qqi1) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 (L.toFun Y)) (@Cash.Proof.normAtom _ _ _)
                            (@Cash.Proof.aj _ _ _ _)) qq39
                          have qq41 := Cash.Proof.normAdd _ _ _ _ _ qq36 qq40 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                          have qq42 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq43 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq44 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let qq45 := Cash.Proof.pre qqi1 1 (Cash.Proof.pre (M.toFun Y) 1 Cash.Proof.eps)
                          have qq46 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq47 := Cash.Proof.both _ _ _ _ _ _ _ qq44 qq46 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
                          have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq43 qq47 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
                          have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq42 qq48 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
                          have qq50 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq51 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq52 := Cash.Proof.both _ _ _ _ _ _ _ qq50 qq51 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
                          have qq53 := Cash.Proof.both _ _ _ _ _ _ _ qq49 qq52 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
                          have qq54 := @Cash.Proof.normAtom (Scale.R g) qq4 (M.toFun qq2)
                          have qq55 := Cash.Proof.normAdd _ _ _ _ _ qq15 qq54 (@Cash.Proof.aj _ _ _ _)
                          let qq56 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
                          let qq57 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq5
                          let qq58 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
                          let qq59 := Cash.Proof.node qq57 (Cash.Proof.node qq58 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq45))
                          let qq60 := Cash.Proof.node qq56 qq59
                          have qq61 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq27) qq60
                          have qq62 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq4 qq56 qq59) qq61
                          let qq63 := Cash.Proof.pre (M.toFun qq2) 1 Cash.Proof.eps
                          let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
                          let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq33
                          let qq66 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
                          let qq67 := Cash.Proof.node qq65 qq64
                          have qq68 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) qq4 qq64 qq65) (@Cash.Proof.aj (Scale.R g) qq4 qq66 qq67)
                          have qq69 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq27) qq60) (Cash.Proof.node qq66 qq67)
                          have qq70 := Cash.Proof.normSub _ _ _ _ _ qq55 (Cash.Proof.normNeg _ _ _ qq41 qq53) (Cash.Proof.both _ _ _ _ _ _ _ qq62 qq68 qq69)
                          have qq72 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qqi1 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ qqi1 _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qqi1)
                            (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) qq4 (M.toFun X)) (@Cash.Proof.mulL _ _ _ _ _ _ qq34 _ qq31 qq29 (@Cash.Proof.aj _ _ _ qq34))
                          have qq73 := Cash.Proof.normAdd _ _ _ _ _ qq72 (@Cash.Proof.normMul _ _ qqi1 _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq4 qqi1) (@Cash.Proof.normAtom _ _ _) qq38) (@Cash.Proof.left0 _ _ _ qq34 _ _ _
                            (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ qq34))
                          have qq74 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let qq75 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
                          have qq76 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq27) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq45)) (Cash.Proof.node qq34 qq75)
                          have qq77 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq4 qq34 qq75) qq76
                          have qq78 := Cash.Proof.normSub _ _ _ _ _ qq73 (Cash.Proof.normNeg _ _ _ qq54 qq74) qq77
                          have qq79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq78 (@convex _ A V M X Y _ p q)
                          have qq80 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq81 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq82 := @Cash.Proof.left1 (Scale.R g) _ qq58 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq45) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq45) Cash.Proof.z qq58 qq81 (@Cash.Proof.azr (Scale.R g) qq4 qq58)
                          have qq83 := Cash.Proof.left1 _ _ _ _ _ qq82 (@Cash.Proof.aj (Scale.R g) qq4 qq57 qq58)
                          let qq84 := Cash.Proof.node qq57 qq58
                          have qq85 := Cash.Proof.left1 _ _ _ _ _ qq83 (@Cash.Proof.aj (Scale.R g) qq4 qq56 qq84)
                          have qq86 := Cash.Proof.both _ _ _ _ _ _ _ qq80 qq85 (@Cash.Proof.azl _ _ _)
                          have qq87 := @Cash.Proof.cLeaf (Scale.R g) qq4 qq33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq88 := Cash.Proof.both _ _ _ _ _ _ _ qq87 qq74 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)
                          have qq89 := @Cash.Proof.left1 (Scale.R g) _ qq66 qq67 (Cash.Proof.node qq34 qq75) Cash.Proof.z qq66 qq88 (@Cash.Proof.azr (Scale.R g) qq4 qq66)
                          have qq90 := @Cash.Proof.aj (Scale.R g) qq4 (Cash.Proof.node qq56 qq84) qq66
                          have qq93 := fun (qq1 : ¬L.toFun qq2 + M.toFun qq2 ≤ (1 - qqi1) * (L.toFun X + M.toFun X) + qqi1 * (L.toFun Y + M.toFun Y)) => have qq71 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq70
                            (@Cash.Proof.negLE _ _ _ _ qq1) :); have qq91 := (Cash.Proof.hadd _ _ _ _ _ qq71 qq79 (Cash.Proof.both _ _ _ _ _ _ _ qq86 qq89 qq90) :); have qq92 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq26 qq91
                            (@Cash.Proof.both _ _ _ qq22 _ qq66 _ _ _ (@Cash.Proof.both _ _ qq20 qq19 qq56 qq84 _ _ _ (@Cash.Proof.cLeaf _ _ qq16 _ _ rfl) (@Cash.Proof.both _ _ _ _ qq57 qq58 _ _ _ qq43 qq44 (@Cash.Proof.azl
                            (Scale.R g) qq4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)) qq50 (@Cash.Proof.azl (Scale.R g) qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq92 :)
                          exact Classical.byContradiction qq93)
  shift _ _ := by simp
  sort X Y := by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Scale.instIsStrictOrderedRingR g
                  let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                  have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (L.toFun X)) (@Cash.Proof.normAtom (Scale.R g) q3 (L.toFun Y)) (@Cash.Proof.ajs _ _ _ _)
                  have q5 := @Cash.Proof.normAtom (Scale.R g) q3 (L.toFun (X ⊓ Y))
                  have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (L.toFun (X ⊔ Y))
                  have q7 := Cash.Proof.normAdd _ _ _ _ _ q5 q6 (@Cash.Proof.ajs _ _ _ _)
                  let q8 := Cash.Proof.pre (L.toFun (X ⊔ Y)) 1 Cash.Proof.eps
                  have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q10 := Cash.Proof.pre (L.toFun (X ⊓ Y)) 1 Cash.Proof.eps
                  have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q12 := Cash.Proof.both _ _ _ _ _ _ _ q9 q11 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  let q13 := Cash.Proof.pre (L.toFun X) 1 Cash.Proof.eps
                  let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                  let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                  let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                  let q17 := Cash.Proof.node q14 q15
                  have q18 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) q3 q14 q15) (@Cash.Proof.aj (Scale.R g) q3 q16 q17)
                  let q19 := Cash.Proof.pre (L.toFun Y) 1 Cash.Proof.eps
                  let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                  let q21 := Cash.Proof.node q16 q17
                  have q22 := Cash.Proof.left1 _ _ _ _ _ q18 (@Cash.Proof.aj (Scale.R g) q3 q20 q21)
                  have q23 := @Cash.Proof.normSub _ q3 _ _ _ _ _ q4 (Cash.Proof.normNeg _ _ _ q7 q12) q22
                  have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (@sort g A V L X Y)
                  have q25 := @Cash.Proof.normAtom (Scale.R g) q3 (M.toFun (X ⊓ Y))
                  have q26 := Cash.Proof.normAdd _ _ _ _ _ q5 q25 (@Cash.Proof.ajs _ _ _ _)
                  have q27 := @Cash.Proof.normAtom (Scale.R g) q3 (M.toFun (X ⊔ Y))
                  have q28 := Cash.Proof.normAdd _ _ _ _ _ q6 q27 (@Cash.Proof.ajs _ _ _ _)
                  let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                  let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                  let q31 := Cash.Proof.pre (M.toFun (X ⊔ Y)) 1 Cash.Proof.eps
                  let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                  let q33 := Cash.Proof.node q30 q29
                  have q34 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q29 q30) (@Cash.Proof.aj (Scale.R g) q3 q32 q33)
                  let q35 := Cash.Proof.pre (M.toFun (X ⊓ Y)) 1 Cash.Proof.eps
                  let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                  have q37 := @Cash.Proof.aj (Scale.R g) q3 q36 (Cash.Proof.node q32 q33)
                  have q38 := Cash.Proof.normAdd _ _ _ _ _ q26 q28 (Cash.Proof.left1 _ _ _ _ _ q34 q37)
                  have q39 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (L.toFun X)) (@Cash.Proof.normAtom (Scale.R g) q3 (M.toFun X)) (@Cash.Proof.ajs _ _ q14 _)
                  have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (L.toFun Y)) (@Cash.Proof.normAtom (Scale.R g) q3 (M.toFun Y)) (@Cash.Proof.aj _ _ q20 _)
                  let q41 := Cash.Proof.pre (M.toFun X) 1 Cash.Proof.eps
                  let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                  let q43 := Cash.Proof.pre (M.toFun Y) 1 Cash.Proof.eps
                  let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                  have q45 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q20 q42) (Cash.Proof.node q14 q44)
                  have q46 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q42 q20) (@Cash.Proof.aj (Scale.R g) q3 q14 q44) q45
                  have q47 := @Cash.Proof.cLeaf (Scale.R g) q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q48 := @Cash.Proof.cLeaf (Scale.R g) q3 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q50 := @Cash.Proof.cLeaf (Scale.R g) q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q51 := @Cash.Proof.cLeaf (Scale.R g) q3 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q54 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q39 q40 q46) q53
                  let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
                  let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                  let q57 := Cash.Proof.node q55 q29
                  have q58 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q29 q55) (@Cash.Proof.aj (Scale.R g) q3 q56 q57)
                  let q59 := Cash.Proof.node q56 q57
                  have q60 := Cash.Proof.left1 _ _ _ _ _ q58 (@Cash.Proof.aj (Scale.R g) q3 q30 q59)
                  let q61 := Cash.Proof.node q30 q59
                  have q62 := Cash.Proof.left1 _ _ _ _ _ q60 (@Cash.Proof.aj (Scale.R g) q3 q32 q61)
                  have q63 := @Cash.Proof.aj (Scale.R g) q3 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                  let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                  let q65 := Cash.Proof.node q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
                  have q66 := Cash.Proof.right1 _ _ _ _ _ q63 (@Cash.Proof.aj (Scale.R g) q3 q64 q65)
                  have q67 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q64 q65) (Cash.Proof.node q32 q61)
                  have q68 := Cash.Proof.normSub _ _ _ _ _ q38 q54 (Cash.Proof.both _ _ _ _ _ _ _ q66 q62 q67)
                  have q70 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (M.toFun X)) (@Cash.Proof.normAtom (Scale.R g) q3 (M.toFun Y)) (@Cash.Proof.aj (Scale.R g) q3 q42 q44)
                  have q71 := Cash.Proof.normAdd _ _ _ _ _ q25 q27 (@Cash.Proof.aj (Scale.R g) q3 q36 q32)
                  have q72 := @Cash.Proof.cLeaf (Scale.R g) q3 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q73 := @Cash.Proof.cLeaf (Scale.R g) q3 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                  let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                  have q77 := @Cash.Proof.aj (Scale.R g) q3 (Cash.Proof.node q75 q42) (Cash.Proof.node q76 q44)
                  have q78 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) q3 q42 q75) (@Cash.Proof.ajs (Scale.R g) q3 q44 q76) q77
                  have q79 := Cash.Proof.normSub _ _ _ _ _ q70 (Cash.Proof.normNeg _ _ _ q71 q74) q78
                  have q80 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 (@sort g A V M X Y)
                  have q81 := @Cash.Proof.cLeaf (Scale.R g) q3 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q82 := @Cash.Proof.left0 (Scale.R g) _ q55 q29 q44 Cash.Proof.z q29 q81 (@Cash.Proof.azl (Scale.R g) q3 q29)
                  let q83 := Cash.Proof.node q56 q29
                  have q84 := @Cash.Proof.left1 (Scale.R g) _ q56 q57 q44 q29 q83 q82 (@Cash.Proof.aj (Scale.R g) q3 q56 q29)
                  have q85 := Cash.Proof.left1 _ _ _ _ _ q84 (@Cash.Proof.aj (Scale.R g) q3 q30 q83)
                  have q86 := Cash.Proof.both _ _ _ _ _ _ _ q73 q85 (@Cash.Proof.azl _ _ _)
                  have q87 := @Cash.Proof.cLeaf (Scale.R g) q3 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q88 := Cash.Proof.both _ _ _ _ _ _ _ q72 q87 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q89 := Cash.Proof.left1 _ _ _ _ _ q88 (@Cash.Proof.azr (Scale.R g) q3 q64)
                  let q90 := Cash.Proof.node q30 q83
                  have q91 := Cash.Proof.both _ _ _ _ _ _ _ q89 q86 (@Cash.Proof.aj (Scale.R g) q3 q64 q90)
                  have q92 := @Cash.Proof.cLeaf (Scale.R g) q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q93 := @Cash.Proof.cLeaf (Scale.R g) q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q94 := Cash.Proof.both _ _ _ _ _ _ _ q50 q93 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q95 := @Cash.Proof.both (Scale.R g) _ q16 q17 q30 q83 Cash.Proof.z Cash.Proof.z Cash.Proof.z q92 q94 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q96 := @Cash.Proof.both (Scale.R g) _ q20 q21 q64 q90 Cash.Proof.z Cash.Proof.z Cash.Proof.z q47 q95 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q98 := fun (q1 : ¬L.toFun (X ⊓ Y) + M.toFun (X ⊓ Y) + (L.toFun (X ⊔ Y) + M.toFun (X ⊔ Y)) ≤ L.toFun X + M.toFun X + (L.toFun Y + M.toFun Y)) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68
                    (@Cash.Proof.negLE _ _ _ _ q1) :); have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 (Cash.Proof.hadd _ _ _ _ _ q69 q80 q91) q96 :); (Cash.Proof.hfalse q97 :)
                  exact Classical.byContradiction q98)
  nonneg _ := by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q2 := @Scale.instIsStrictOrderedRingR g
                  let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                  have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                    (@Cash.Proof.azr _ _ _)) (@nonneg g A V L qi1)
                  have q5 := @Cash.Proof.normAtom (Scale.R g) q3 (L.toFun qi1)
                  have q6 := @Cash.Proof.normAtom (Scale.R g) q3 (M.toFun qi1)
                  have q7 := Cash.Proof.normAdd _ _ _ _ _ q5 q6 (@Cash.Proof.ajs _ _ _ _)
                  have q8 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (M.toFun qi1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q9 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q10 := Cash.Proof.both _ _ _ _ _ _ _ q8 q9 (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z)
                  have q11 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (M.toFun qi1) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps)))
                  have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q7 q10) q11
                  have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q6 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (@Cash.Proof.azl (Scale.R g) q3 Cash.Proof.z))
                    (@Cash.Proof.azr _ _ _)) (@nonneg g A V M qi1)
                  have q15 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (M.toFun qi1) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q16 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps))
                  have q19 := fun (q1 : ¬0 ≤ L.toFun qi1 + M.toFun qi1) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q17 := (Cash.Proof.hadd _ _ _ _ _ q13 q14
                    (Cash.Proof.left0 _ _ _ _ _ q15 q16) :); have q18 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q17 q9 :); (Cash.Proof.hfalse q18 :)
                  exact Classical.byContradiction q19)
  zero := by simp

def scale (a : g.R) : Loss V where
  toFun X := max a 0 * L X
  legal_to := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (max a 0) J)) (Plot.app (Plot.app (Plot.app (legal_toFun J) (legal_auto V J)) (legal_auto L J)) ‹Plot x›)
  penalty := by (set_option backward.isDefEq.respectTransparency false in
                 have q5 := @le_refl (Scale.R g) instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder 0
                 exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => have q6 := (fun (q4 : Obj.El q1) => @le_max_of_le_right _ _ _ a _ q5 :); have q14 := (fun (q7 : Probe) => have q12 := (fun (q8 : Probe) (q9 : Obj.El
                   (Arr q8.obj q7.obj)) (q10 : Obj.El q8.obj → Obj.El q1) (q11 : Plot q10) => @legal_auto _ _ _ (@allObj g A) V q8 :); (@plot_fun q7 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i =>
                   instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => V) q12 :) :); have q22 := (fun (q15 : Probe) => have q20 := (fun (q16 : Probe) (q17 : Obj.El (Arr q16.obj q15.obj)) (q18 : Obj.El q16.obj → Obj.El q1)
                   (q19 : Plot q18) => @legal_auto _ _ _ (@instAllLegal g A V) L q16 :); (@plot_fun q15 (fun i => Obj.El q1) (fun i x => Loss V) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace)
                   (fun i i_1 => L) q20 :) :); have q23 := (Petit.of_knotted (@Knotted.const q1 (Loss V) L) q22 :); have q24 := (penalty_toFun (Petit.of_knotted (@Knotted.const q1 A.Obj V) q14) q23 q3 :);
                   (RichRules.mul_penalty_left q6 (@Global.const g q1 (max a 0)) q24 :))
  convex X Y _ p q := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qqi1
                          let qq2 := max a 0
                          let qq3 := L.toFun (Pt.seg X Y qqi1)
                          have qq4 := @Scale.instIsStrictOrderedRingR g
                          let qq5 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := qq4 }
                          have qq6 := And.right (@Cash.Rules.max_rule (Scale.R g) qq5 a 0)
                          have qq7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ qq2 _ _ _ _ (@Cash.Proof.normAtom _ _ qq2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                            (@Cash.Proof.azr _ _ _)) (And.left qq6)
                          let qq8 := Cash.Proof.pre (L.toFun X) 1 Cash.Proof.eps
                          have qq9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq5 qq8) rfl
                          have qq10 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq8)
                          have qq11 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq10 rfl
                          have qq12 := Cash.Proof.mulL _ _ _ _ _ _ qq9 qq11 (@Cash.Proof.aj _ _ _ _)
                          have qq13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub _ _ _ qqi1 _ _ _ (@Cash.Proof.normOne _ _) (@Cash.Proof.normNeg _ _ qqi1 _ _ (@Cash.Proof.normAtom _ _ qqi1) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                            (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.normAtom (Scale.R g) qq5 (L.toFun X)) qq12
                          let qq14 := Cash.Proof.pre (L.toFun Y) 1 Cash.Proof.eps
                          have qq15 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq14)
                          have qq16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
                          have qq17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 qqi1) (@Cash.Proof.normAtom (Scale.R g) qq5 (L.toFun Y)) qq16
                          have qq18 := Cash.Proof.normAdd _ _ _ _ _ qq13 qq17 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                          let qq19 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                          have qq20 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 qq3) qq20
                          let qq22 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qqi1 1 qq8)
                          let qq23 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq19
                          have qq24 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq8) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qqi1 1 qq14))) (Cash.Proof.node qq22 qq23)
                          have qq25 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R g) qq5 qq22 qq23) qq24
                          have qq26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq18 qq21 qq25) (@convex _ A V L X Y _ p q)
                          have qq27 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq8)
                          have qq28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq27 rfl
                          have qq29 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq14)
                          have qq30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR qqi1 _ _ _ 1 qq29) (@Eq.refl Bool true)
                          let qq31 := Cash.Proof.pre qq2 1 qq8
                          let qq32 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq31
                          let qq33 := Cash.Proof.pre qq2 1 qq14
                          let qq34 := Cash.Proof.pre qqi1 1 qq33
                          let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq34
                          have qq36 := Cash.Proof.mulR _ _ _ _ _ _ qq28 qq30 (@Cash.Proof.ajs (Scale.R g) qq5 qq32 qq35)
                          have qq37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR qqi1 _ _ _ 1 qq27) rfl
                          have qq38 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq19)
                          have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq38 rfl
                          let qq40 := Cash.Proof.pre qqi1 1 qq31
                          let qq41 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq40
                          let qq42 := Cash.Proof.pre qq2 1 qq19
                          have qq43 := @Cash.Proof.aj (Scale.R g) qq5 qq41 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq42)
                          have qq44 := Cash.Proof.mulR _ _ _ _ _ _ qq36 (Cash.Proof.mulR _ _ _ _ _ _ qq37 qq39 qq43) (@Cash.Proof.aj _ _ _ _)
                          have qq45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Scale.R g) qq5 qq31) (@Eq.refl Bool true)
                          have qq46 := Cash.Proof.preL qqi1 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq31)
                          have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq46 rfl
                          have qq48 := @Cash.Proof.mulL (Scale.R g) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qqi1 1 Cash.Proof.eps)) qq32 qq32 qq41 (Cash.Proof.node qq32 qq41) qq45 qq47
                            (@Cash.Proof.aj (Scale.R g) qq5 qq32 qq41)
                          have qq49 := @Cash.Proof.cLeaf (Scale.R g) qq5 (Cash.Proof.pre qqi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 qqi1) qq49
                          have qq51 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qqi1 1 Cash.Proof.eps))
                          have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Scale.R g) qq5) qq50 qq51
                          have qq53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 qq2) (@Cash.Proof.normAtom (Scale.R g) qq5 (L.toFun X)) qq28
                          have qq54 := @Cash.Proof.preL (Scale.R g) _ qqi1 Cash.Proof.eps qq33 qq33 1 (@Cash.Proof.epsL (Scale.R g) qq5 qq33)
                          have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 (@Eq.refl Bool true)
                          have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq29 rfl
                          let qq57 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                          have qq58 := @Cash.Proof.normMul (Scale.R g) _ qq2 (L.toFun Y) qq57 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq33) (@Cash.Proof.normAtom (Scale.R g) qq5 qq2) (@Cash.Proof.normAtom (Scale.R g) qq5
                            (L.toFun Y)) qq56
                          have qq59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) qq5 qqi1) qq58 qq55
                          have qq60 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq52 qq53 qq48) qq59 (@Cash.Proof.left0 _ _ qq32 qq41 qq35 _ _ (@Cash.Proof.ajs (Scale.R g) qq5 qq32 qq35) (@Cash.Proof.aj _ _ _ qq41))
                          have qq61 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have qq62 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have qq63 := @Cash.Proof.cLeaf (Scale.R g) qq5 qq31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let qq64 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq34
                          let qq65 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq31
                          have qq66 := @Cash.Proof.both (Scale.R g) _ qq35 qq32 qq64 qq65 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq62 qq63 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
                          have qq67 := Cash.Proof.both _ _ _ _ _ _ _ qq66 qq61 (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)
                          have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
                          let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq42
                          have qq70 := @Cash.Proof.normMul (Scale.R g) _ qq2 qq3 qq57 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) qq69 (@Cash.Proof.normAtom (Scale.R g) qq5 qq2) (@Cash.Proof.normAtom (Scale.R g) qq5 qq3) qq68
                          let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq40
                          have qq72 := @Cash.Proof.aj (Scale.R g) qq5 (Cash.Proof.node qq64 qq65) (Cash.Proof.node qq71 qq69)
                          have qq73 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R g) qq5 qq69 qq71) qq72
                          have qq74 := Cash.Proof.normSub _ _ _ _ _ qq70 (Cash.Proof.normNeg _ _ _ qq60 qq67) qq73
                          have qq77 := fun (qq1 : ¬qq2 * qq3 ≤ (1 - qqi1) * (qq2 * L.toFun X) + qqi1 * (qq2 * L.toFun Y)) => have qq75 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq74 (@Cash.Proof.negLE _ _ _ _ qq1) :);
                            have qq76 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq7 qq26 qq44) qq75 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ qq66 (@Cash.Proof.both _ _ qq41 _ qq71 qq69 _ _ _ qq61
                            (@Cash.Proof.cLeaf _ _ qq42 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R g) qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq76 :)
                          exact Classical.byContradiction qq77)
  shift _ _ := by simp
  sort X Y := by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := max a 0
                  let q3 := L.toFun (X ⊓ Y)
                  let q4 := L.toFun (X ⊔ Y)
                  have q5 := @Scale.instIsStrictOrderedRingR g
                  let q6 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
                  have q7 := And.right (@Cash.Rules.max_rule (Scale.R g) q6 a 0)
                  have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                    (@Cash.Proof.azr _ _ _)) (And.left q7)
                  have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 (L.toFun X)) (@Cash.Proof.normAtom (Scale.R g) q6 (L.toFun Y)) (@Cash.Proof.ajs _ _ _ _)
                  have q10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q6 q3) (@Cash.Proof.normAtom (Scale.R g) q6 q4) (@Cash.Proof.aj _ _ _ _)
                  let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
                  have q12 := @Cash.Proof.cLeaf (Scale.R g) q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q13 := Cash.Proof.pre q4 1 Cash.Proof.eps
                  have q14 := @Cash.Proof.cLeaf (Scale.R g) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                  let q16 := Cash.Proof.pre (L.toFun Y) 1 Cash.Proof.eps
                  let q17 := Cash.Proof.pre (L.toFun X) 1 Cash.Proof.eps
                  have q18 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13))
                  have q19 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q10 q15) q18
                  have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@sort g A V L X Y)
                  have q21 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q16)
                  have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                  have q23 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q17)
                  have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                  let q25 := Cash.Proof.pre q2 1 q16
                  let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                  let q27 := Cash.Proof.pre q2 1 q17
                  let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                  have q29 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs (Scale.R g) q6 q26 q28)
                  have q30 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q11)
                  have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q30 rfl
                  have q32 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R g) q6 q13)
                  have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
                  let q34 := Cash.Proof.pre q2 1 q11
                  let q35 := Cash.Proof.pre q2 1 q13
                  have q36 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                  have q37 := Cash.Proof.mulR _ _ _ _ _ _ q29 (Cash.Proof.mulR _ _ _ _ _ _ q31 q33 q36) (@Cash.Proof.ajs _ _ _ _)
                  have q38 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul _ _ q2 _ _ _ q28 (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normAtom (Scale.R g) q6 (L.toFun X)) q24) (@Cash.Proof.normMul _ _ q2 _ _ _ q26
                    (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normAtom (Scale.R g) q6 (L.toFun Y)) q22) (@Cash.Proof.aj (Scale.R g) q6 q28 q26)
                  have q39 := @Cash.Proof.cLeaf (Scale.R g) q6 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q40 := @Cash.Proof.cLeaf (Scale.R g) q6 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                  let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                  have q43 := @Cash.Proof.both (Scale.R g) _ q28 q26 q41 q42 Cash.Proof.z Cash.Proof.z Cash.Proof.z q39 q40 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)
                  have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                  let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                  let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                  have q47 := @Cash.Proof.normMul (Scale.R g) _ q2 q3 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) q46 (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 q3) q44
                  have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                  let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                  have q50 := @Cash.Proof.normMul (Scale.R g) _ q2 q4 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q49 (@Cash.Proof.normAtom (Scale.R g) q6 q2) (@Cash.Proof.normAtom (Scale.R g) q6 q4) q48
                  have q51 := Cash.Proof.normAdd _ _ _ _ _ q47 q50 (@Cash.Proof.aj (Scale.R g) q6 q46 q49)
                  have q52 := @Cash.Proof.aj (Scale.R g) q6 (Cash.Proof.node q46 q49) (Cash.Proof.node q41 q42)
                  have q53 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q38 q43) q52
                  have q56 := fun (q1 : ¬q2 * q3 + q2 * q4 ≤ q2 * L.toFun X + q2 * L.toFun Y) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (@Cash.Proof.negLE _ _ _ _ q1) :);
                    have q55 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q20 q37) q54 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ q46 q49 _ _ _ (@Cash.Proof.cLeaf _ _ q34 _ _ rfl)
                    (@Cash.Proof.cLeaf _ _ q35 _ _ rfl) (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) q43 (@Cash.Proof.azl (Scale.R g) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q55 :)
                  exact Classical.byContradiction q56)
  nonneg _ := by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q2 := @Scale.instIsStrictOrderedRingR g
                  let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                  have q4 := And.right (@Cash.Rules.max_rule (Scale.R g) q3 a 0)
                  have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                    (@Cash.Proof.azr _ _ _)) (And.left q4)
                  have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                    (@Cash.Proof.azr _ _ _)) (@nonneg g A V L qi1)
                  have q7 := @Cash.Proof.epsL (Scale.R g) q3 (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps)
                  have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (max a 0) _ _ _ 1 q7) rfl
                  have q9 := @Cash.Proof.normAtom (Scale.R g) q3 (L.toFun qi1)
                  have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q3 (max a 0)) q9 q8
                  have q11 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (max a 0) 1 (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q12 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max a 0) 1 (Cash.Proof.pre (L.toFun qi1) 1 Cash.Proof.eps)))
                  have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q10 q11) q12
                  have q16 := fun (q1 : ¬0 ≤ max a 0 * L.toFun qi1) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q15 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                    (Cash.Proof.hmul _ _ _ _ _ q5 q6 q8) q14 q11 :); (Cash.Proof.hfalse q15 :)
                  exact Classical.byContradiction q16)
  zero := by simp

instance : Zero (Loss V) := ⟨nil V⟩
instance : Add (Loss V) := ⟨plus⟩
instance : SMul g.R (Loss V) := ⟨fun a L => L.scale a⟩

@[simp] theorem zero_apply (X : V.Pt) : (0 : Loss V) X = 0 := rfl
@[simp] theorem add_apply (X : V.Pt) : (L+M) X = L X + M X := rfl
@[simp] theorem smul_apply (a : g.R) (X : V.Pt) : (a • L) X = max a 0 * L X := rfl

instance : AddCommMonoid (Loss V) where
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := nsmulRec

@[simp] theorem sum_apply {ι} (s : Finset ι) (f : ι → Loss V) (X : V.Pt) :
    (∑ i ∈ s, f i) X = ∑ i ∈ s, f i X := by
  classical induction s using Finset.induction_on <;> simp_all

theorem legal_zero : Legal (fun v : A.Obj => (0 : Loss v)) := by
  change Legal (@nil _ A)
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → Plot fun i => nil (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I v hv => (?_ : Plot fun i => nil (v i))
  apply plot <;> dsimp only [nil] <;> (first
                                       | (set_option backward.isDefEq.respectTransparency false in
                                          have q5 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → A.Pt (v (ieval q2 j))) (q4 : Plot q3) => @legal_auto _ _ _ (Scale.instAllLegalR g) 0 q1
                                          exact @plot_fun I (fun i => A.Pt (v i)) (fun i x => Scale.R g) A.ptSpace (Space.witness (internalSpace Dyn)) (fun i => A.lawPt (v i)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i x =>
                                            0) q5)
                                       | (set_option backward.isDefEq.respectTransparency false in
                                          exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => TwoWay.penalty (@TwoWay.const g q1 0)))
theorem legal_add : Legal (fun (v : A.Obj) (l m : Loss v) => l + m) := by
  change Legal (@plus _ A)
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Loss (x i)), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Loss (x i)), Plot x_2 → Plot fun i => plus (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv l hl m hm => (?_ : Plot fun i => plus (l i) (m i))
  apply plot <;> dsimp only [plus] <;> (first
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           have q10 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → A.Pt (v (ieval q2 j))) (q4 : Plot q3) => have q5 := (Plot.app (@legal_ieval_const q1.obj I.obj q2 q1)
                                             (plot_id q1) :); have q6 := (Plot.app (@legal_toFun g A q1) (Plot.app (Plot.asLegal hv q1) q5) :); have q7 := (Plot.app (Plot.app q6 (Plot.app (Plot.asLegal hl q1) q5)) q4 :);
                                             have q8 := (Plot.app (Plot.app q6 (Plot.app (Plot.asLegal hm q1) q5)) q4 :); (Plot.app (Plot.app (@Scale.legal_add g q1) q7) q8 :)
                                           exact @plot_fun I (fun i => A.Pt (v i)) (fun i x => Scale.R g) A.ptSpace (Space.witness (internalSpace Dyn)) (fun i => A.lawPt (v i)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g)
                                             (fun i X => (l i).toFun X + (m i).toFun X) q10)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                             (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => v (ieval q2 q5) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                             have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                             have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9)
                                             (Petit.knotted q12) :); have q22 := (fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) =>
                                             have q19 := (Plot.app (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hv q15) q19 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace
                                             (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q20 :) :); have q28 := (fun (q23 : Obj.El q1) (q24 : Obj.El q1)
                                             (q25 : ieval q2 q23 ≍ ieval q2 q24) => have q26 := (@HEq.refl (Loss (v (ieval q2 q23))) (l (ieval q2 q23)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q23) (fun i' => l (ieval q2 q23) ≍ l i') q26
                                             (ieval q2 q24) (eq_of_heq q25) :) :); have q29 := (RichMeta.Knot.plug (OnKernel.all q28) (Petit.knotted q12) :); have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : Obj.El
                                             (Arr q31.obj q30.obj)) (q33 : Obj.El q31.obj → Obj.El q1) (q34 : Plot q33) => have q35 := (Plot.app (@legal_ieval_const q1 I.obj q2 q31) q34 :); (Plot.app (Plot.asLegal hl q31) q35 :) :);
                                             (@plot_fun q30 (fun i => Obj.El q1) (fun i x => Loss (v (ieval q2 x))) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => l
                                             (ieval q2 i_1)) q36 :) :); have q39 := (penalty_toFun (Petit.of_knotted q13 q22) (Petit.of_knotted q29 q38) q4 :); have q45 := (fun (q40 : Obj.El q1) (q41 : Obj.El q1)
                                             (q42 : ieval q2 q40 ≍ ieval q2 q41) => have q43 := (@HEq.refl (Loss (v (ieval q2 q40))) (m (ieval q2 q40)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q40) (fun i' => m (ieval q2 q40) ≍ m i') q43
                                             (ieval q2 q41) (eq_of_heq q42) :) :); have q46 := (RichMeta.Knot.plug (OnKernel.all q45) (Petit.knotted q12) :); have q55 := (fun (q47 : Probe) => have q53 := (fun (q48 : Probe) (q49 : Obj.El
                                             (Arr q48.obj q47.obj)) (q50 : Obj.El q48.obj → Obj.El q1) (q51 : Plot q50) => have q52 := (Plot.app (@legal_ieval_const q1 I.obj q2 q48) q51 :); (Plot.app (Plot.asLegal hm q48) q52 :) :);
                                             (@plot_fun q47 (fun i => Obj.El q1) (fun i x => Loss (v (ieval q2 x))) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => m
                                             (ieval q2 i_1)) q53 :) :); have q56 := (penalty_toFun (Petit.of_knotted q13 q22) (Petit.of_knotted q46 q55) q4 :); (Penalty.add q39 q56 :)))
theorem legal_smul : Legal (fun (v : A.Obj) (a : g.R) (l : Loss v) => a • l) := by
  change Legal (fun (v : A.Obj) (a : g.R) (l : Loss v) => l.scale a)
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : Obj.El ↑I → Scale.R g), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Loss (x i)), Plot x_2 → Plot fun i => scale (x_2 i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv a ha l hl => (?_ : Plot fun i => scale (l i) (a i))
  apply plot <;> dsimp only [scale] <;> (first
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have q11 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → A.Pt (v (ieval q2 j))) (q4 : Plot q3) => have q5 := (Plot.app (@legal_ieval_const q1.obj I.obj q2 q1)
                                              (plot_id q1) :); have q6 := (Plot.app (@Scale.legal_max g q1) (Plot.app (Plot.asLegal ha q1) q5) :); have q7 := (Plot.app q6 (@legal_auto _ _ _ (Scale.instAllLegalR g) 0 q1) :);
                                              have q8 := (Plot.app (@legal_toFun g A q1) (Plot.app (Plot.asLegal hv q1) q5) :); have q9 := (Plot.app (Plot.app q8 (Plot.app (Plot.asLegal hl q1) q5)) q4 :);
                                              (Plot.app (Plot.app (@Scale.legal_mul g q1) q7) q9 :)
                                            exact @plot_fun I (fun i => A.Pt (v i)) (fun i x => Scale.R g) A.ptSpace (Space.witness (internalSpace Dyn)) (fun i => A.lawPt (v i)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g)
                                              (fun i X => max (a i) 0 * (l i).toFun X) q11)
                                         | (set_option backward.isDefEq.respectTransparency false in
                                            have q6 := @le_refl (Scale.R g) instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder 0
                                            exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => have q7 := (fun (q5 : Obj.El q1) => @le_max_of_le_right _ _ _ (a
                                              (ieval q2 q5)) _ q6 :); have q12 := (fun (q8 : Obj.El q1) (q9 : Obj.El q1) (q10 : ieval q2 q8 ≍ ieval q2 q9) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q8) (fun i' => a (ieval q2 q8) ≍ a i')
                                              (@HEq.refl (Scale.R g) (a (ieval q2 q8))) (ieval q2 q9) (eq_of_heq q10) :); have q14 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _
                                              (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :); have q15 := (@Boxed.petit _ _ (fun (q13 : Obj.El q1) => Probe.test I) (ieval q2) q14
                                              (@Knotted.const q1 NSA.Obj I.obj) :); have q16 := (RichMeta.Knot.plug (OnKernel.all q12) (Petit.knotted q15) :); have q25 := (fun (q17 : Probe) => have q23 := (fun (q18 : Probe) (q19 : Obj.El
                                              (Arr q18.obj q17.obj)) (q20 : Obj.El q18.obj → Obj.El q1) (q21 : Plot q20) => have q22 := (Plot.app (@legal_ieval_const q1 I.obj q2 q18) q21 :); (Plot.app (Plot.asLegal ha q18) q22 :) :);
                                              (@plot_fun q17 (fun i => Obj.El q1) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q1) (fun i x =>
                                              Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => a (ieval q2 i_1)) q23 :) :); have q26 := (Global.max (Petit.global (Petit.of_knotted q16 q25)) (@Global.const g q1 0) :); have q31 := (fun
                                              (q27 : Obj.El q1) (q28 : Obj.El q1) (q29 : ieval q2 q27 ≍ ieval q2 q28) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q27) (fun i' => v (ieval q2 q27) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q27)))
                                              (ieval q2 q28) (eq_of_heq q29) :); have q32 := (RichMeta.Knot.plug (OnKernel.all q31) (Petit.knotted q15) :); have q41 := (fun (q33 : Probe) => have q39 := (fun (q34 : Probe) (q35 : Obj.El
                                              (Arr q34.obj q33.obj)) (q36 : Obj.El q34.obj → Obj.El q1) (q37 : Plot q36) => have q38 := (Plot.app (@legal_ieval_const q1 I.obj q2 q34) q37 :); (Plot.app (Plot.asLegal hv q34) q38 :) :);
                                              (@plot_fun q33 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q39 :) :);
                                              have q47 := (fun (q42 : Obj.El q1) (q43 : Obj.El q1) (q44 : ieval q2 q42 ≍ ieval q2 q43) => have q45 := (@HEq.refl (Loss (v (ieval q2 q42))) (l (ieval q2 q42)) :); (@Eq.ndrec (Obj.El I.obj)
                                              (ieval q2 q42) (fun i' => l (ieval q2 q42) ≍ l i') q45 (ieval q2 q43) (eq_of_heq q44) :) :); have q48 := (RichMeta.Knot.plug (OnKernel.all q47) (Petit.knotted q15) :); have q57 := (fun
                                              (q49 : Probe) => have q55 := (fun (q50 : Probe) (q51 : Obj.El (Arr q50.obj q49.obj)) (q52 : Obj.El q50.obj → Obj.El q1) (q53 : Plot q52) => have q54 := (Plot.app
                                              (@legal_ieval_const q1 I.obj q2 q50) q53 :); (Plot.app (Plot.asLegal hl q50) q54 :) :); (@plot_fun q49 (fun i => Obj.El q1) (fun i x => Loss (v (ieval q2 x))) (internalSpace Dyn) (space A)
                                              (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => l (ieval q2 i_1)) q55 :) :); have q58 := (penalty_toFun (Petit.of_knotted q32 q41)
                                              (Petit.of_knotted q48 q57) q4 :); (RichRules.mul_penalty_left q7 q26 q58 :)))

variable {B : Arena g} {U : B.Obj}

def pull (i : U.Iso V) : Loss U where
  toFun X := L (i X)
  legal_to := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_toFun J) (legal_auto V J)) (legal_auto L J)) (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Iso.legal_toFun J) (legal_auto U J)) (legal_auto V J))
    (legal_auto i J)) ‹Plot x›)
  penalty := by (set_option backward.isDefEq.respectTransparency false in
                 exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → B.Pt U) (q3 : Richly q2) => have q11 := (fun (q4 : Probe) => have q9 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El q1) (q8 : Plot q7) =>
                   @legal_auto _ _ _ (@allObj g A) V q5 :); (@plot_fun q4 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => V) q9 :) :);
                   have q19 := (fun (q12 : Probe) => have q17 := (fun (q13 : Probe) (q14 : Obj.El (Arr q13.obj q12.obj)) (q15 : Obj.El q13.obj → Obj.El q1) (q16 : Plot q15) => @legal_auto _ _ _ (@instAllLegal g A V) L q13 :); (@plot_fun q12
                   (fun i => Obj.El q1) (fun i x => Loss V) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => L) q17 :) :); have q20 := (Petit.of_knotted (@Knotted.const q1
                   (Loss V) L) q19 :); have q28 := (fun (q21 : Probe) => have q26 := (fun (q22 : Probe) (q23 : Obj.El (Arr q22.obj q21.obj)) (q24 : Obj.El q22.obj → Obj.El q1) (q25 : Plot q24) => @legal_auto _ _ _ (@allObj g B) U q22 :);
                   (@plot_fun q21 (fun i => Obj.El q1) (fun i x => B.Obj) (internalSpace Dyn) B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj) (fun i i_1 => U) q26 :) :); have q37 := (fun (q29 : Probe) =>
                   have q35 := (fun (q30 : Probe) (q31 : Obj.El (Arr q30.obj q29.obj)) (q32 : Obj.El q30.obj → Obj.El q1) (q33 : Plot q32) => @legal_auto _ _ _ (@Obj.Iso.instAllLegal g B U A V) i q30 :); (@plot_fun q29 (fun i => Obj.El q1)
                   (fun i x => Obj.Iso U V) (internalSpace Dyn) (Obj.Iso.space B A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Obj.Iso.instLawSpace) (fun i_1 i_2 => i) q35 :) :); have q38 := (Petit.of_knotted (@Knotted.const q1
                   (Obj.Iso U V) i) q37 :); have q39 := (Obj.Iso.rich_toFun (Petit.of_knotted (@Knotted.const q1 B.Obj U) q28) (Petit.of_knotted (@Knotted.const q1 A.Obj V) q11) q38 q3 :);
                   (penalty_toFun (Petit.of_knotted (@Knotted.const q1 A.Obj V) q11) q20 q39 :))
  convex _ _ _ p q := by dsimp only; rw [i.map_seg]; exact L.convex _ _ p q
  shift _ _ := by rw [i.map_shift,L.shift]
  sort _ _ := by rw [i.map_inf,i.map_sup]; exact L.sort ..
  nonneg _ := L.nonneg _
  zero := by simp

@[simp] theorem pull_apply (i : U.Iso V) (X) : L.pull i X = L (i X) := rfl

theorem legal_pull :
    Legal (fun (v : A.Obj) (l : Loss v) (u : B.Obj) (i : u.Iso v) => l.pull i) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Loss (x i)), Plot x_1 → ∀ (x_2 : Obj.El ↑I → B.Obj), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → Obj.Iso (x_2 i) (x i)), Plot x_3 → Plot fun i => pull
    (x_1 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I v hv l hl u hu i hi => (?_ : Plot fun i_1 => pull (l i_1) (i i_1))
  apply plot <;> dsimp only [pull] <;> (first
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           have q10 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → B.Pt (u (ieval q2 j))) (q4 : Plot q3) => have q5 := (Plot.app (@legal_ieval_const q1.obj I.obj q2 q1)
                                             (plot_id q1) :); have q6 := (Plot.app (@legal_toFun g A q1) (Plot.app (Plot.asLegal hv q1) q5) :); have q7 := (Plot.app (@Obj.Iso.legal_toFun g B A q1) (Plot.app (Plot.asLegal hu q1) q5) :);
                                             have q8 := (Plot.app (Plot.app q7 (Plot.app (Plot.asLegal hv q1) q5)) (Plot.app (Plot.asLegal hi q1) q5) :); (Plot.app (Plot.app q6 (Plot.app (Plot.asLegal hl q1) q5)) (Plot.app q8 q4) :)
                                           exact @plot_fun I (fun i => B.Pt (u i)) (fun i x => Scale.R g) B.ptSpace (Space.witness (internalSpace Dyn)) (fun i => B.lawPt (u i)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g)
                                             (fun i_1 X => (l i_1).toFun ((i i_1).toFun X)) q10)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → B.Pt (u (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                             (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => v (ieval q2 q5) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                             have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                             have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9)
                                             (Petit.knotted q12) :); have q22 := (fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) =>
                                             have q19 := (Plot.app (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hv q15) q19 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace
                                             (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q20 :) :); have q28 := (fun (q23 : Obj.El q1) (q24 : Obj.El q1)
                                             (q25 : ieval q2 q23 ≍ ieval q2 q24) => have q26 := (@HEq.refl (Loss (v (ieval q2 q23))) (l (ieval q2 q23)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q23) (fun i' => l (ieval q2 q23) ≍ l i') q26
                                             (ieval q2 q24) (eq_of_heq q25) :) :); have q29 := (RichMeta.Knot.plug (OnKernel.all q28) (Petit.knotted q12) :); have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : Obj.El
                                             (Arr q31.obj q30.obj)) (q33 : Obj.El q31.obj → Obj.El q1) (q34 : Plot q33) => have q35 := (Plot.app (@legal_ieval_const q1 I.obj q2 q31) q34 :); (Plot.app (Plot.asLegal hl q31) q35 :) :);
                                             (@plot_fun q30 (fun i => Obj.El q1) (fun i x => Loss (v (ieval q2 x))) (internalSpace Dyn) (space A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawSpace) (fun i i_1 => l
                                             (ieval q2 i_1)) q36 :) :); have q43 := (fun (q39 : Obj.El q1) (q40 : Obj.El q1) (q41 : ieval q2 q39 ≍ ieval q2 q40) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q39) (fun i' => u (ieval q2 q39) ≍ u i')
                                             (@HEq.refl B.Obj (u (ieval q2 q39))) (ieval q2 q40) (eq_of_heq q41) :); have q44 := (RichMeta.Knot.plug (OnKernel.all q43) (Petit.knotted q12) :); have q53 := (fun (q45 : Probe) =>
                                             have q51 := (fun (q46 : Probe) (q47 : Obj.El (Arr q46.obj q45.obj)) (q48 : Obj.El q46.obj → Obj.El q1) (q49 : Plot q48) => have q50 := (Plot.app (@legal_ieval_const q1 I.obj q2 q46) q49 :);
                                             (Plot.app (Plot.asLegal hu q46) q50 :) :); (@plot_fun q45 (fun i => Obj.El q1) (fun i x => B.Obj) (internalSpace Dyn) B.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => B.lawObj)
                                             (fun i i_1 => u (ieval q2 i_1)) q51 :) :); have q59 := (fun (q54 : Obj.El q1) (q55 : Obj.El q1) (q56 : ieval q2 q54 ≍ ieval q2 q55) => have q57 := (@HEq.refl (Obj.Iso (u (ieval q2 q54)) (v
                                             (ieval q2 q54))) (i (ieval q2 q54)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q54) (fun i' => i (ieval q2 q54) ≍ i i') q57 (ieval q2 q55) (eq_of_heq q56) :) :); have q60 := (RichMeta.Knot.plug
                                             (OnKernel.all q59) (Petit.knotted q12) :); have q69 := (fun (q61 : Probe) => have q67 := (fun (q62 : Probe) (q63 : Obj.El (Arr q62.obj q61.obj)) (q64 : Obj.El q62.obj → Obj.El q1)
                                             (q65 : Plot q64) => have q66 := (Plot.app (@legal_ieval_const q1 I.obj q2 q62) q65 :); (Plot.app (Plot.asLegal hi q62) q66 :) :); (@plot_fun q61 (fun i => Obj.El q1) (fun i x => Obj.Iso (u
                                             (ieval q2 x)) (v (ieval q2 x))) (internalSpace Dyn) (Obj.Iso.space B A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Obj.Iso.instLawSpace) (fun i_1 i_2 => i (ieval q2 i_2)) q67 :) :);
                                             have q70 := (Obj.Iso.rich_toFun (Petit.of_knotted q44 q53) (Petit.of_knotted q13 q22) (Petit.of_knotted q60 q69) q4 :);
                                             (penalty_toFun (Petit.of_knotted q13 q22) (Petit.of_knotted q29 q38) q70 :)))

/-- Positive-part displacement charge. Offset is clamped to ≤0. -/
def owe (i : V.Aut) (a : g.R) : Loss V where
  toFun X := (i X).owe X (min a 0)
  legal_to := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Pt.legal_owe J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Iso.legal_toFun J) (legal_auto V J)) (legal_auto V J))
                   (legal_auto i J)) ‹Plot x›)) ‹Plot x›) (legal_auto (min a 0) J)
  penalty := by (set_option backward.isDefEq.respectTransparency false in
                 exact fun (q1 : NSA.Obj) (q2 : Obj.El q1 → A.Pt V) (q3 : Richly q2) => have q11 := (fun (q4 : Probe) => have q9 := (fun (q5 : Probe) (q6 : Obj.El (Arr q5.obj q4.obj)) (q7 : Obj.El q5.obj → Obj.El q1) (q8 : Plot q7) =>
                   @legal_auto _ _ _ (@allObj g A) V q5 :); (@plot_fun q4 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => V) q9 :) :);
                   have q20 := (fun (q12 : Probe) => have q18 := (fun (q13 : Probe) (q14 : Obj.El (Arr q13.obj q12.obj)) (q15 : Obj.El q13.obj → Obj.El q1) (q16 : Plot q15) => @legal_auto _ _ _ (@Obj.Iso.instAllLegal g A V A V) i q13 :);
                   (@plot_fun q12 (fun i => Obj.El q1) (fun i x => Obj.Aut V) (internalSpace Dyn) (Obj.Iso.space A A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Obj.Iso.instLawSpace) (fun i_1 i_2 => i) q18 :) :);
                   have q21 := (Petit.of_knotted (@Knotted.const q1 (Obj.Aut V) i) q20 :); have q22 := (Obj.Iso.rich_toFun (Petit.of_knotted (@Knotted.const q1 A.Obj V) q11) (Petit.of_knotted (@Knotted.const q1 A.Obj V) q11) q21 q3 :);
                   have q31 := (fun (q23 : Probe) => have q29 := (fun (q24 : Probe) (q25 : Obj.El (Arr q24.obj q23.obj)) (q26 : Obj.El q24.obj → Obj.El q1) (q27 : Plot q26) => @legal_auto _ _ _ (Scale.instAllLegalR g) (min a 0) q24 :);
                   (@plot_fun q23 (fun i => Obj.El q1) (fun i x => Scale.R g) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 =>
                   min a 0) q29 :) :); have q32 := (Petit.of_knotted (@Knotted.const q1 (Scale.R g) (min a 0)) q31 :); (TwoWay.penalty (Pt.twoway_owe q22 q3 q32) :))
  convex _ _ _ p q := by dsimp only; rw [i.map_seg]; exact Pt.owe_seg _ _ _ _ _ p q
  shift _ _ := by rw [i.map_shift,Pt.owe_shift_shift]
  sort _ _ := by rw [i.map_inf,i.map_sup]; exact Pt.owe_sort ..
  nonneg _ := by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q2 := @Scale.instIsStrictOrderedRingR g
                  let q3 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
                  have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                    (@Cash.Proof.azr _ _ _)) (@Pt.owe_nonneg g A V (i.toFun qi1) qi1 (min a 0))
                  have q5 := @Cash.Proof.normAtom (Scale.R g) q3 (Pt.owe (i.toFun qi1) qi1 (min a 0))
                  have q6 := @Cash.Proof.cLeaf (Scale.R g) q3 (Cash.Proof.pre (Pt.owe (i.toFun qi1) qi1 (min a 0)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q7 := @Cash.Proof.azl (Scale.R g) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Pt.owe (i.toFun qi1) qi1 (min a 0)) 1 Cash.Proof.eps))
                  have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q3) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                  have q11 := fun (q1 : ¬0 ≤ Pt.owe (i.toFun qi1) qi1 (min a 0)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q9 q6) :)
                  exact Classical.byContradiction q11)
  zero := by simp only [i.map_zero,Pt.owe_self]; (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := min a 0
                                                  let q3 := max q2 0
                                                  let q4 := q3 * Obj.mass V
                                                  have q6 := @Scale.instIsStrictOrderedRingR g
                                                  let q7 : (Cash.Proof.Setup (Scale.R g)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                                                  let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                  let q9 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                                  have q10 := And.right (@Cash.Rules.max_rule (Scale.R g) q7 q2 0)
                                                  have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _)
                                                    (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) (And.left q10)
                                                  have q12 := @Cash.Proof.cLeaf (Scale.R g) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q13 := @Cash.Proof.epsL (Scale.R g) q7 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
                                                  have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q13) rfl
                                                  let q16 := Cash.Proof.pre q3 1 (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps)
                                                  have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R g) q7 q16) (@Eq.refl Bool true)
                                                  have q19 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q3) (@Cash.Proof.normAtom (Scale.R g) q7 (Obj.mass V)) q14
                                                  let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                  have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (Cash.Proof.normNeg _ _ _ q20 q19) (@Cash.Proof.azl (Scale.R g) q7 q21)
                                                  have q23 := fun (q18 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 0) => Cash.Proof.certify _ _ _ _ q22 q18
                                                  have q26 := fun (q24 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 q4) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ q20 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
                                                    (Scale.R g) q7) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q24
                                                  have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)
                                                  have q29 := @Cash.Proof.azr (Scale.R g) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Obj.mass V) 1 Cash.Proof.eps))
                                                  have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 (Obj.mass V)) q28 q29
                                                  have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (@Obj.mass_nonneg g A V)
                                                  have q32 := @Cash.Proof.cLeaf (Scale.R g) q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q34 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.gt q21) => have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q27 (Cash.Proof.hmul _ _ _ _ _ q11 q31 q14) q32 :);
                                                    (Cash.Proof.hfalse q33 :)
                                                  have q41 := fun (q39 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ q2 q3 _ q9 _ (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normNeg _ _ q3 _ q9
                                                    (@Cash.Proof.normAtom (Scale.R g) q7 q3) q12) (@Cash.Proof.aj _ _ _ q9)) q39
                                                  have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) (@Cash.Proof.normNeg _ _ q3 _ q9 (@Cash.Proof.normAtom (Scale.R g) q7 q3) q12) (@Cash.Proof.azl
                                                    (Scale.R g) q7 q9)
                                                  have q45 := fun (q42 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q43 q42
                                                  have q50 := And.right (@Cash.Rules.min_rule (Scale.R g) q7 a 0)
                                                  have q51 := @Cash.Proof.cLeaf (Scale.R g) q7 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R g) q7 q2) q51
                                                  have q53 := @Cash.Proof.azl (Scale.R g) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                  have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R g) q7) q52 q53
                                                  have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 (And.left q50)
                                                  have q58 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)) => have q48 := (fun (q46 : Cash.Proof.Holds Cash.Proof.Kind.eq q9) => Cash.Proof.hfalse
                                                    (@Cash.Proof.hadd _ _ _ _ q9 _ _ q46 q38 (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true))) :); have q49 := (Or.resolve_right (Or.imp q41 q45 (And.right q10)) q48 :);
                                                    have q56 := (Cash.Proof.hadd _ _ _ _ _ q55 q38 (@Cash.Proof.aj _ _ _ _) :); have q57 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q56 (@Cash.Proof.both _ _ _ q9 _ _ _ _ _ q51
                                                    (@Cash.Proof.cLeaf _ _ q8 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R g) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q57 :)
                                                  have q60 := fun (q1 : ¬q4 = 0) => have q35 := (Or.resolve_left (Or.imp q23 q26 (Cash.Proof.neCases _ _ _ q1)) q34 :); have q37 := (fun (q5 : Cash.Proof.Holds Cash.Proof.Kind.ge q9) =>
                                                    have q15 := (Cash.Proof.heqMul _ _ _ (Cash.Proof.heq _ _ q11 q5 q12) q14 :); have q36 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q15 q17) q35 q32 :);
                                                    (Cash.Proof.hfalse q36 :) :); (Or.elim (@Cash.Proof.branchWeak _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) q37 q58 :)
                                                  exact Classical.byContradiction q60)

@[simp] theorem owe_apply (i : V.Aut) (a) (X) : owe i a X = (i X).owe X (min a 0) := rfl

theorem legal_owe : Legal (@owe _ A) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → A.Obj), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Obj.Aut (x i)), Plot x_1 → ∀ (x_2 : Obj.El ↑I → Scale.R g), Plot x_2 → Plot fun i => owe (x_1 i) (x_2 i) from fun I => plot_fun fun J r x a =>
    plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv i hi a ha => (?_ : Plot fun i_1 => owe (i i_1) (a i_1))
  apply plot <;> dsimp only [owe] <;> (first
                                       | (set_option backward.isDefEq.respectTransparency false in
                                          have q12 := fun (q1 : Probe) (q2 : Obj.El (Arr q1.obj I.obj)) (q3 : (j : Obj.El q1.obj) → A.Pt (v (ieval q2 j))) (q4 : Plot q3) => have q5 := (Plot.app (@legal_ieval_const q1.obj I.obj q2 q1)
                                            (plot_id q1) :); have q6 := (Plot.app (@Pt.legal_owe g A q1) (Plot.app (Plot.asLegal hv q1) q5) :); have q7 := (Plot.app (@Obj.Iso.legal_toFun g A A q1) (Plot.app (Plot.asLegal hv q1) q5) :);
                                            have q8 := (Plot.app (Plot.app q7 (Plot.app (Plot.asLegal hv q1) q5)) (Plot.app (Plot.asLegal hi q1) q5) :); have q9 := (Plot.app (@Scale.legal_min g q1) (Plot.app (Plot.asLegal ha q1) q5) :);
                                            have q10 := (Plot.app q9 (@legal_auto _ _ _ (Scale.instAllLegalR g) 0 q1) :); (Plot.app (Plot.app (Plot.app q6 (Plot.app q8 q4)) q4) q10 :)
                                          exact @plot_fun I (fun i => A.Pt (v i)) (fun i x => Scale.R g) A.ptSpace (Space.witness (internalSpace Dyn)) (fun i => A.lawPt (v i)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g)
                                            (fun i_1 X => Pt.owe ((i i_1).toFun X) X (min (a i_1) 0)) q12)
                                       | (set_option backward.isDefEq.respectTransparency false in
                                          exact fun (q1 : NSA.Obj) (q2 : Obj.El (Arr q1 I.obj)) (q3 : (j : Obj.El q1) → A.Pt (v (ieval q2 j))) (q4 : Richly q3) => have q9 := (fun (q5 : Obj.El q1) (q6 : Obj.El q1)
                                            (q7 : ieval q2 q5 ≍ ieval q2 q6) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q5) (fun i' => v (ieval q2 q5) ≍ v i') (@HEq.refl A.Obj (v (ieval q2 q5))) (ieval q2 q6) (eq_of_heq q7) :);
                                            have q11 := (@RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 q1 I.obj q2) (@RichMeta.internal_push q1 _ _ _ _ _ (@isInternal_const q1 _ _) (@IsInternal.boxed q1 q1 _ (@IsInternal.id q1))) :);
                                            have q12 := (@Boxed.petit _ _ (fun (q10 : Obj.El q1) => Probe.test I) (ieval q2) q11 (@Knotted.const q1 NSA.Obj I.obj) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q9) (Petit.knotted q12) :);
                                            have q22 := (fun (q14 : Probe) => have q20 := (fun (q15 : Probe) (q16 : Obj.El (Arr q15.obj q14.obj)) (q17 : Obj.El q15.obj → Obj.El q1) (q18 : Plot q17) => have q19 := (Plot.app
                                            (@legal_ieval_const q1 I.obj q2 q15) q18 :); (Plot.app (Plot.asLegal hv q15) q19 :) :); (@plot_fun q14 (fun i => Obj.El q1) (fun i x => A.Obj) (internalSpace Dyn) A.objSpace (fun i =>
                                            instLawElInternalSpaceDyn q1) (fun i x => A.lawObj) (fun i i_1 => v (ieval q2 i_1)) q20 :) :); have q28 := (fun (q23 : Obj.El q1) (q24 : Obj.El q1) (q25 : ieval q2 q23 ≍ ieval q2 q24) =>
                                            have q26 := (@HEq.refl (Obj.Aut (v (ieval q2 q23))) (i (ieval q2 q23)) :); (@Eq.ndrec (Obj.El I.obj) (ieval q2 q23) (fun i' => i (ieval q2 q23) ≍ i i') q26 (ieval q2 q24) (eq_of_heq q25) :) :);
                                            have q29 := (RichMeta.Knot.plug (OnKernel.all q28) (Petit.knotted q12) :); have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : Obj.El (Arr q31.obj q30.obj))
                                            (q33 : Obj.El q31.obj → Obj.El q1) (q34 : Plot q33) => have q35 := (Plot.app (@legal_ieval_const q1 I.obj q2 q31) q34 :); (Plot.app (Plot.asLegal hi q31) q35 :) :); (@plot_fun q30 (fun i =>
                                            Obj.El q1) (fun i x => Obj.Aut (v (ieval q2 x))) (internalSpace Dyn) (Obj.Iso.space A A) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Obj.Iso.instLawSpace) (fun i_1 i_2 => i
                                            (ieval q2 i_2)) q36 :) :); have q39 := (Obj.Iso.rich_toFun (Petit.of_knotted q13 q22) (Petit.of_knotted q13 q22) (Petit.of_knotted q29 q38) q4 :); have q50 := (fun (q40 : Obj.El q1)
                                            (q41 : Obj.El q1) (q42 : a (ieval q2 q40) ≍ a (ieval q2 q41)) => have q48 := (fun (q43 : Scale.R g) (q44 : Scale.R g) (q45 : q43 = q44) => have q46 := (@HEq.refl (Scale.R g) (min (a
                                            (ieval q2 q40)) q43) :); (@Eq.ndrec _ q43 (fun a' => min (a (ieval q2 q40)) q43 ≍ min (a (ieval q2 q40)) a') q46 q44 q45 :) :); (@Eq.ndrec (Scale.R g) (a (ieval q2 q40)) (fun a' =>
                                            ∀ (a_1 a'_1 : Scale.R g), a_1 = a'_1 → min (a (ieval q2 q40)) a_1 ≍ min a' a'_1) q48 (a (ieval q2 q41)) (eq_of_heq q42) 0 0 (eq_of_heq (@HEq.refl (Scale.R g) 0)) :) :); have q55 := (fun
                                            (q51 : Obj.El q1) (q52 : Obj.El q1) (q53 : ieval q2 q51 ≍ ieval q2 q52) => @Eq.ndrec (Obj.El I.obj) (ieval q2 q51) (fun i' => a (ieval q2 q51) ≍ a i') (@HEq.refl (Scale.R g) (a (ieval q2 q51)))
                                            (ieval q2 q52) (eq_of_heq q53) :); have q56 := (RichMeta.Knot.plug (OnKernel.all q55) (Petit.knotted q12) :); have q67 := (fun (q57 : Probe) => have q65 := (fun (q58 : Probe) (q59 : Obj.El
                                            (Arr q58.obj q57.obj)) (q60 : Obj.El q58.obj → Obj.El q1) (q61 : Plot q60) => have q62 := (Plot.app (@legal_ieval_const q1 I.obj q2 q58) q61 :); have q63 := (Plot.app (@Scale.legal_min g q58)
                                            (Plot.app (Plot.asLegal ha q58) q62) :); (Plot.app q63 (@legal_auto _ _ _ (Scale.instAllLegalR g) 0 q58) :) :); (@plot_fun q57 (fun i => Obj.El q1) (fun i x => Scale.R g) (internalSpace Dyn)
                                            (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn q1) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i i_1 => min (a (ieval q2 i_1)) 0) q65 :) :);
                                            have q68 := (Petit.of_knotted (RichMeta.Knot.plug (OnKernel.all q50) q56) q67 :); (TwoWay.penalty (Pt.twoway_owe q39 q4 q68) :)))

end Loss
end OAI.NumberTheory.RankCircuits.Arena
