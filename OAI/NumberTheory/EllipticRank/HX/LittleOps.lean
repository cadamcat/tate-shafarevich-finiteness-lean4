-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.MatrixZ
public import OAI.NumberTheory.EllipticRank.HX.LittleIndex

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Scale Harp UnionObj

/-- Arrow for the Little wire signature: value-moderate integer matrix. -/
abbrev Arr (A B : Wire G) := G.MatZ B.ix A.ix

section
attribute [local implicit_reducible] prod
variable (A B : Wire G)

def id : Arr A A := MatZ.id G _
def fst : Arr (prod A B) A := MatZ.pick (hp := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty A.ix) B.ix) J) a)) G left
def snd : Arr (prod A B) B := MatZ.pick (hp := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty A.ix) B.ix) J) a)) G right

variable {A B} {D : Wire G}

def pair (f : Arr D A) (g : Arr D B) : Arr D (prod A B) :=
  ⟨fork f.entry g.entry, by exact fun I => plot_fork (legal_auto A.ix I) (legal_auto B.ix I) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto A.ix I)) (legal_auto D.ix I)) (plot_proof fun i => A.small))
                              (plot_proof fun i => D.small)) (legal_auto f I)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto B.ix I)) (legal_auto D.ix I)) (plot_proof fun i => B.small)) (plot_proof
    fun i => D.small)) (legal_auto g I))⟩

@[simp] theorem pair_left (f : Arr D A) (g : Arr D B) (i j) :
    pair f g (left i) j = f i j :=
  congrFun (fork_left f.entry g.entry i) j
@[simp] theorem pair_right (f : Arr D A) (g : Arr D B) (i j) :
    pair f g (right i) j = g i j :=
  congrFun (fork_right f.entry g.entry i) j

variable (A B)
def inl : Arr A (prod A B) := pair (id _) 0
def inr : Arr B (prod A B) := pair 0 (id _)

theorem legal_id : Legal (@id G) := by unfold id; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (MatZ.legal_id J) (Plot.app (Wire.legal_ix J) a)) (plot_proof fun i => (x i).small)

set_option maxRecDepth 100000 in
theorem legal_fst : Legal (@fst G) := by unfold fst; (set_option backward.isDefEq.respectTransparency false in
                                                               let q25 := internalSpace Dyn
                                                               let q36 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2
                                                               have q50 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                               have q61 := @Wire.small G
                                                               have q64 := fun (q62 : Wire G) (q63 : Wire G) => @Wire.small G (prod q62 q63)
                                                               have q80 : (∀ (q65 q66 : Wire G) (q67 : Probe), Plot fun (i : NSA.Obj.El q67.obj) (i_1 : NSA.Obj.El q65.ix) => Transfer.Prog.read (Sigma q36) (fun (ρ : Sigma q36) =>
                                                                 ρ.fst.fst.snd ⊕ ρ.fst.snd) (fun (ρ : Sigma q36) => Sum.inl ρ.snd) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q36 q65.ix (Transfer.Prog.push
                                                                 ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                 (GermKit.U.standard Type) Transfer.Prog.empty q65.ix) q66.ix) i_1) (UnionObj q65.ix q66.ix) (left._proof_1 i_1)) := fun (q65 : Wire G) (q66 : Wire G) (q67 : Probe) =>
                                                                 let q74 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                 (GermKit.U.standard Type) Transfer.Prog.empty q65.ix) q66.ix :); have q76 := (fun (q68 : Probe) (q69 : NSA.Obj.El (NSA.Arr q68.obj q67.obj))
                                                                 (q70 : NSA.Obj.El q68.obj → NSA.Obj.El q65.ix) (q71 : Plot q70) => have q73 := (fun (q72 : NSA.Obj.El q68.obj) => @left._proof_1 q65.ix q66.ix (q70 q72) :);
                                                                 have q75 := (Transfer.Prog.plot_push _ q36 (@legal_auto _ _ _ q50 q74 q68) q71 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q75 :) :); let q77 := (UnionObj q65.ix q66.ix :);
                                                                 have q78 := (@left._proof_1 q65.ix q66.ix :); (@plot_fun q67 (fun i => NSA.Obj.El q65.ix) (fun i x => NSA.Obj.El q77) q25 q25 (fun i => instLawElInternalSpaceDyn q65.ix)
                                                                                                                  (fun i x => instLawElInternalSpaceDyn q77) (fun i i_1 => Transfer.Prog.read (Sigma q36) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ =>
                                                                                                                  Sum.inl ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q36 q65.ix q74 i_1) q77 (q78 i_1)) q76 :)
                                                               exact fun (q1 : Probe) => have q82 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Wire G) (q5 : Plot q4) => have q60 := (fun
                                                                 (q6 : Probe) (q7 : NSA.Obj.El (NSA.Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Wire G) (q9 : Plot q8) => have q10 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6)
                                                                 (plot_id q6) :); have q11 := (Plot.app (@Wire.legal_ix G q6) (Plot.app (Plot.asLegal q5 q6) q10) :); have q12 := (Plot.app (@legal_prod G q6) (Plot.app
                                                                 (Plot.asLegal q5 q6) q10) :); have q13 := (Plot.app (Plot.app (@MatZ.legal_pick G q6) q11) (Plot.app (@Wire.legal_ix G q6) (Plot.app q12 q9)) :); have q15 := (fun
                                                                 (q14 : NSA.Obj.El q6.obj) => @Wire.small G (q4 (ieval q7 q14)) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q19 := (fun
                                                                 (q17 : NSA.Obj.El q6.obj) => @Wire.small G (prod (q4 (ieval q7 q17)) (q8 q17)) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q16 q19 (@plot_proof q6 _ q19) :); have q38 := (fun
                                                                 (q21 : Probe) (q22 : NSA.Obj.El (NSA.Arr q21.obj q6.obj)) (q23 : (j : NSA.Obj.El q21.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q22 j))).ix) (q24 : Plot q23) => have q28 := (fun
                                                                 (q26 : NSA.Obj.El q21.obj) => @left._proof_1 ((q4 (ieval q7 (ieval q22 q26))).ix) ((q8 (ieval q22 q26)).ix) (q23 q26) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                 (Option Unit))) Transfer.Prog.empty q21 :); have q30 := (Plot.app (@legal_ieval_const q21.obj q6.obj q22 q21) (plot_id q21) :); have q31 := (Plot.app
                                                                 (@legal_ieval_const q6.obj q2.obj q7 q21) q30 :); have q32 := (Plot.app (@Wire.legal_ix G q21) (Plot.app (Plot.asLegal q5 q21) q31) :); have q33 := (Transfer.Prog.plot_push _
                                                                 (fun ρ => Type) q29 q32 :); have q34 := (Plot.app (@Wire.legal_ix G q21) (Plot.app (Plot.asLegal q9 q21) q30) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                 Type) q33 q34 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 (Transfer.Prog.plot_push _ q36 q35 q24) :) :); have q39 := (@plot_fun q6 (fun i => NSA.Obj.El (q4 (ieval q7 i)).ix)
                                                                 (fun i x => NSA.Obj.El (UnionObj (q4 (ieval q7 i)).ix (q8 i).ix)) q25 q25 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 i)).ix) (fun i x => instLawElInternalSpaceDyn
                                                                 (UnionObj (q4 (ieval q7 i)).ix (q8 i).ix)) (fun i i_1 => Transfer.Prog.read (Sigma q36) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push
                                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) q36 (q4 (ieval q7 i)).ix (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 i)).ix) (q8 i).ix) i_1) (UnionObj (q4 (ieval q7 i)).ix (q8 i).ix)
                                                                 (left._proof_1 i_1)) q38 :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q20 (fun i => left) q39 :);
                                                                 have q58 : (∀ (q41 : NSA.Obj.El q6.obj) (q42 : Probe), Plot fun (i : NSA.Obj.El q42.obj) (i_1 : NSA.Obj.El (q4 (ieval q7 q41)).ix) => Transfer.Prog.read (Sigma q36) (fun
                                                                   (ρ : Sigma q36) => ρ.fst.fst.snd ⊕ ρ.fst.snd) (fun (ρ : Sigma q36) => Sum.inl ρ.snd) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q36 (q4 (ieval q7 q41)).ix
                                                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                   (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 q41)).ix) (q8 q41).ix) i_1) (UnionObj (q4 (ieval q7 q41)).ix (q8 q41).ix) (left._proof_1 i_1)) := (fun
                                                                 (q41 : NSA.Obj.El q6.obj) => let q46 := ((q4 (ieval q7 q41)).ix :); let q51 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q46) (q8 q41).ix :); let q54 := (UnionObj q46 (q8 q41).ix :);
                                                                 have q55 := (@left._proof_1 q46 ((q8 q41).ix) :); (fun (q42 : Probe) => have q53 := (fun (q43 : Probe) (q44 : NSA.Obj.El (NSA.Arr q43.obj q42.obj))
                                                                 (q45 : NSA.Obj.El q43.obj → NSA.Obj.El q46) (q47 : Plot q45) => have q49 := (fun (q48 : NSA.Obj.El q43.obj) => @left._proof_1 q46 ((q8 q41).ix) (q45 q48) :);
                                                                 have q52 := (Transfer.Prog.plot_push _ q36 (@legal_auto _ _ _ q50 q51 q43) q47 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q52 :) :); (@plot_fun q42 (fun i =>
                                                                 NSA.Obj.El q46) (fun i x => NSA.Obj.El q54) q25 q25 (fun i => instLawElInternalSpaceDyn q46) (fun i x => instLawElInternalSpaceDyn q54) (fun i i_1 => Transfer.Prog.read
                                                                 (Sigma q36) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inl ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q36 q46 q51 i_1) q54 (q55 i_1)) q53 :) :) :);
                                                                 have q59 := (@plot_proof _ (fun (i : NSA.Obj.El q6.obj) => (Legal (α := NSA.Obj.El (q4 (ieval q7 i)).ix → NSA.Obj.El (prod (q4 (ieval q7 i)) (q8 i)).ix) left)) q58 :);
                                                                 (@Plot.app _ _ _ _ _ _ _ _ q40 q58 q59 :) :); (@plot_fun q2 (fun i => Wire G) (fun i x => MatZ G (q4 i).ix (prod (q4 i) x).ix) (internalSpace Dyn) q25 (fun i =>
                                                                 instLawWireInternalSpaceDyn) (fun i x => MatZ.instLawInternalSpaceDyn) (fun i B => MatZ.pick G left (q80 (q4 i) B)) q60 :) :);
                                                                 (@plot_fun q1 (fun i => Wire G) (fun i x => (B : Wire G) → MatZ G x.ix (prod x B).ix) (internalSpace Dyn) (Space.hom (internalSpace Dyn) q25) (fun i =>
                                                                    instLawWireInternalSpaceDyn) (fun i x => instLawForallHom) (fun i A B => MatZ.pick G left (q80 A B)) q82 :))

set_option maxRecDepth 100000 in
theorem legal_snd : Legal (@snd G) := by unfold snd; (set_option backward.isDefEq.respectTransparency false in
                                                               let q25 := internalSpace Dyn
                                                               have q50 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                               have q61 := @Wire.small G
                                                               have q64 := fun (q62 : Wire G) (q63 : Wire G) => @Wire.small G (prod q62 q63)
                                                               have q80 : (∀ (q65 q66 : Wire G) (q67 : Probe), Plot fun (i : NSA.Obj.El q67.obj) (j : NSA.Obj.El q66.ix) => Transfer.Prog.read
                                                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.snd) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.snd) => ρ.fst.fst.snd ⊕ ρ.fst.snd) (fun
                                                                 (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.snd) => Sum.inr ρ.snd) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                                                 (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.snd) q66.ix (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                                 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q65.ix) q66.ix) j) (UnionObj q65.ix q66.ix)
                                                                 (right._proof_1 j)) := fun (q65 : Wire G) (q66 : Wire G) (q67 : Probe) => let q74 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q65.ix) q66.ix :); have q76 := (fun (q68 : Probe) (q69 : NSA.Obj.El
                                                                 (NSA.Arr q68.obj q67.obj)) (q70 : NSA.Obj.El q68.obj → NSA.Obj.El q66.ix) (q71 : Plot q70) => have q73 := (fun (q72 : NSA.Obj.El q68.obj) => @right._proof_1 q65.ix q66.ix
                                                                 (q70 q72) :); have q75 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) (@legal_auto _ _ _ q50 q74 q68) q71 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q75 :) :);
                                                                 let q77 := (UnionObj q65.ix q66.ix :); have q78 := (@right._proof_1 q65.ix q66.ix :);
                                                                 (@plot_fun q67 (fun i => NSA.Obj.El q66.ix) (fun i x => NSA.Obj.El q77) q25 q25 (fun i => instLawElInternalSpaceDyn q66.ix) (fun i x => instLawElInternalSpaceDyn q77)
                                                                    (fun i j => Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push
                                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) q66.ix q74 j) q77 (q78 j)) q76 :)
                                                               exact fun (q1 : Probe) => have q82 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Wire G) (q5 : Plot q4) => have q60 := (fun
                                                                 (q6 : Probe) (q7 : NSA.Obj.El (NSA.Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Wire G) (q9 : Plot q8) => have q10 := (Plot.app (@MatZ.legal_pick G q6) (Plot.app
                                                                 (@Wire.legal_ix G q6) q9) :); have q11 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q12 := (Plot.app (@legal_prod G q6) (Plot.app
                                                                 (Plot.asLegal q5 q6) q11) :); have q13 := (Plot.app q10 (Plot.app (@Wire.legal_ix G q6) (Plot.app q12 q9)) :); have q15 := (fun (q14 : NSA.Obj.El q6.obj) => @Wire.small G
                                                                 (q8 q14) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 q15 (plot_proof q15) :); have q19 := (fun (q17 : NSA.Obj.El q6.obj) => @Wire.small G (prod (q4 (ieval q7 q17))
                                                                 (q8 q17)) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ q16 q19 (@plot_proof q6 _ q19) :); have q37 := (fun (q21 : Probe) (q22 : NSA.Obj.El (NSA.Arr q21.obj q6.obj))
                                                                 (q23 : (j : NSA.Obj.El q21.obj) → NSA.Obj.El (q8 (ieval q22 j)).ix) (q24 : Plot q23) => have q28 := (fun (q26 : NSA.Obj.El q21.obj) => @right._proof_1 ((q4 (ieval q7
                                                                 (ieval q22 q26))).ix) ((q8 (ieval q22 q26)).ix) (q23 q26) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q21 :);
                                                                 have q30 := (Plot.app (@legal_ieval_const q21.obj q6.obj q22 q21) (plot_id q21) :); have q31 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q21) q30 :);
                                                                 have q32 := (Plot.app (@Wire.legal_ix G q21) (Plot.app (Plot.asLegal q5 q21) q31) :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => Type) q29 q32 :); have q34 := (Plot.app
                                                                 (@Wire.legal_ix G q21) (Plot.app (Plot.asLegal q9 q21) q30) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => Type) q33 q34 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q28
                                                                 (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q35 q24) :) :); have q38 := (@plot_fun q6 (fun i => NSA.Obj.El (q8 i).ix) (fun i x => NSA.Obj.El (UnionObj (q4 (ieval q7 i)).ix
                                                                 (q8 i).ix)) q25 q25 (fun i => instLawElInternalSpaceDyn (q8 i).ix) (fun i x => instLawElInternalSpaceDyn (UnionObj (q4 (ieval q7 i)).ix (q8 i).ix)) (fun i j =>
                                                                 Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2) (Transfer.Prog.push
                                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) (q8 i).ix (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 i)).ix) (q8 i).ix) j) (UnionObj (q4 (ieval q7 i)).ix (q8 i).ix)
                                                                 (right._proof_1 j)) q37 :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q20 (fun i => right) q38 :);
                                                                 have q58 : (∀ (q40 : NSA.Obj.El q6.obj) (q41 : Probe), Plot fun (i : NSA.Obj.El q41.obj) (j : NSA.Obj.El (q8 q40).ix) => Transfer.Prog.read
                                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.snd) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.snd) => ρ.fst.fst.snd ⊕ ρ.fst.snd) (fun
                                                                   (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.snd) => Sum.inr ρ.snd) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                                                   (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.snd) (q8 q40).ix (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                                                                   (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 q40)).ix) (q8 q40).ix) j)
                                                                   (UnionObj (q4 (ieval q7 q40)).ix (q8 q40).ix) (right._proof_1 j)) := (fun (q40 : NSA.Obj.El q6.obj) => let q45 := ((q8 q40).ix :); let q48 := ((q4 (ieval q7 q40)).ix :);
                                                                 let q51 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                 (GermKit.U.standard Type) Transfer.Prog.empty q48) q45 :); let q54 := (UnionObj q48 q45 :); have q55 := (@right._proof_1 q48 q45 :); (fun (q41 : Probe) => have q53 := (fun
                                                                 (q42 : Probe) (q43 : NSA.Obj.El (NSA.Arr q42.obj q41.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El q45) (q46 : Plot q44) => have q49 := (fun (q47 : NSA.Obj.El q42.obj) =>
                                                                 @right._proof_1 q48 q45 (q44 q47) :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) (@legal_auto _ _ _ q50 q51 q42) q46 :);
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q52 :) :); (@plot_fun q41 (fun i => NSA.Obj.El q45) (fun i x => NSA.Obj.El q54) q25 q25 (fun i => instLawElInternalSpaceDyn q45)
                                                                 (fun i x => instLawElInternalSpaceDyn q54) (fun i j => Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.2) (fun ρ => ρ.1.1.2 ⊕ ρ.1.2) (fun ρ => Sum.inr ρ.2)
                                                                 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2) q45 q51 j) q54 (q55 j)) q53 :) :) :); have q59 := (@plot_proof _ (fun (i : NSA.Obj.El q6.obj) =>
                                                                 (Legal (α := NSA.Obj.El (q8 i).ix → NSA.Obj.El (prod (q4 (ieval q7 i)) (q8 i)).ix) right)) q58 :); (@Plot.app _ _ _ _ _ _ _ _ q39 q58 q59 :) :); (@plot_fun q2 (fun i =>
                                                                 Wire G) (fun i x => MatZ G x.ix (prod (q4 i) x).ix) (internalSpace Dyn) q25 (fun i => instLawWireInternalSpaceDyn) (fun i x => MatZ.instLawInternalSpaceDyn) (fun i B =>
                                                                 MatZ.pick G right (q80 (q4 i) B)) q60 :) :); (@plot_fun q1 (fun i => Wire G) (fun i x => (B : Wire G) → MatZ G B.ix (prod x B).ix) (internalSpace Dyn) (Space.hom
                                                                                                                 (internalSpace Dyn) q25) (fun i => instLawWireInternalSpaceDyn) (fun i x => instLawForallHom) (fun i A B => MatZ.pick G right
                                                                                                                 (q80 A B)) q82 :))

theorem legal_pair : Legal (@pair G) := by unfold pair; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (NSA.Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Wire G) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                             (NSA.Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → Wire G) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (NSA.Arr ↑J_2 ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → Wire G) (a_2 : Plot x_2) =>
                                             plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (NSA.Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Arr (x_2 (ieval r_2 j)) (x (ieval r (ieval r_1 (ieval r_2 j))))) (a_3 : Plot x_3) => plot_fun fun
                                             (J_4 : Probe) (r_3 : NSA.Obj.El (NSA.Arr ↑J_4 ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → Arr (x_2 (ieval r_2 (ieval r_3 j))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j))))) (a_4 : Plot x_4) => Plot.app
                                             (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_mk J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.app (legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4)))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (fun {G : Scale} (A B : Wire G) => (prod A B).small) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (plot_proof fun
  (i : NSA.Obj.El ↑J_4) => (x_2 (ieval r_2 (ieval r_3 i))).small)) (plot_fork (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).small)) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (x_2 (ieval r_2 (ieval r_3 i))).small)) (Plot.app
  (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_4)
                                                      (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).small)) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (x_2 (ieval r_2 (ieval r_3 i))).small)) a_4))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (fun {G : Scale} {A B D : Wire G} (f : Arr D A) (g : Arr D B) (I : Probe) => plot_fork (legal_auto A.ix I) (legal_auto B.ix I) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto A.ix I)) (legal_auto D.ix I)) (plot_proof fun (i : NSA.Obj.El ↑I) => A.small)) (plot_proof fun (i : NSA.Obj.El ↑I) => D.small)) (legal_auto f I)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto B.ix I)) (legal_auto D.ix I)) (plot_proof fun (i : NSA.Obj.El ↑I) => B.small)) (plot_proof fun (i : NSA.Obj.El ↑I) => D.small)) (legal_auto g I))) (x_3 (ieval r_3 i)) (x_4 i))

theorem legal_inl : Legal (@inl G) := by unfold inl; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                           (legal_ieval_const r J_1) (plot_id J_1)))) a_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_id J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                           (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_zero J_1) (Plot.app (Wire.legal_ix J_1) a_1)) (Plot.app (Wire.legal_ix J_1) (Plot.app
  (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun i => (x_1 i).small)) (plot_proof fun i => (x (ieval r i)).small))

theorem legal_inr : Legal (@inr G) := by unfold inr; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                           (legal_ieval_const r J_1) (plot_id J_1)))) a_1) a_1) (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_zero J_1) (Plot.app (Wire.legal_ix J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                           (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Wire.legal_ix J_1) a_1)) (plot_proof fun i => (x (ieval r i)).small)) (plot_proof fun i => (x_1 i).small))) (Plot.app (legal_id J_1) a_1)

variable {A B}
theorem fst_pair (f : Arr D A) (g : Arr D B) : (fst _ _).comp (pair f g) = f := by
  refine MatZ.eq_of_entries fun i j => ?_; simp [fst]

theorem snd_pair (f : Arr D A) (g : Arr D B) : (snd _ _).comp (pair f g) = g := by
  refine MatZ.eq_of_entries fun i j => ?_; simp [snd]

theorem sum_id (A B : Wire G) :
    (inl A B).comp (fst _ _) + (inr A B).comp (snd _ _) = id _ := by
  classical
  refine MatZ.eq_of_entries fun z y => ?_
  rw [MatZ.add_entry,MatZ.comp_entry,MatZ.comp_entry]
  rcases UnionObj.cases z with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp [inl,inr,id]
    rw [Integer.sum_eq_single i _ _ _]
    · simp [fst]
    · intro j h; rw [if_neg (Ne.symm h)]
    · exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto A.ix J)) (legal_auto i J)) a) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J)
        (legal_auto A.ix J)) (legal_auto (prod A B).ix J)) (plot_proof fun i => A.small)) (plot_proof fun i => (prod A B).small)) (legal_auto (fst A B) J)) a) (legal_auto y J)) (legal_auto 0 J)
  · simp [inl,inr,id]
    rw [Integer.sum_eq_single i _ _ _]
    · simp [snd]
    · intro j h; rw [if_neg (Ne.symm h)]
    · exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto B.ix J)) (legal_auto i J)) a) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J)
        (legal_auto B.ix J)) (legal_auto (prod A B).ix J)) (plot_proof fun i => B.small)) (plot_proof fun i => (prod A B).small)) (legal_auto (snd A B) J)) a) (legal_auto y J)) (legal_auto 0 J)

end

open Classical

def eval (W : I → Wire G) (i : I) : Arr (pi W) (W i) :=
  if h : G.Small I ∧ Legal W then
    haveI := h.1; have := h.2
    MatZ.pick (hp := by 
                     (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      exact fun (q1 : Probe) => have q2 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q3 := (Plot.app (Plot.app (@legal_slot G q1) q2) (this q1) :); have q5 := (@Plot.app _ _ _ _ _ _ _ _ q3
                        (fun (q4 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q4 : NSA.Obj.El q1.obj) => qi1)) :); have q7 := (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => And.right h) :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q5 (fun
                        (q6 : NSA.Obj.El q1.obj) => And.right h) q7 :); (Plot.app q8 (@legal_auto _ _ _ (instAllLegalEl I) i q1) :))) G (slot W h.2 i)
  else 0

def single (W : I → Wire G) (i : I) : Arr (W i) (pi W) :=
  (eval W i).transpose

def tuple {A : Wire G} {W : I → Wire G} (f : ∀ i, Arr A (W i)) : Arr A (pi W) :=
  if h : G.Small I ∧ Legal W ∧ Legal f then
    haveI := h.1; have := h.2.1; have := h.2.2
    ⟨fun z => f (splitSlot W h.2.1 z).1 (splitSlot W h.2.1 z).2, by (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2
                                                                     let q5 := (pi W).ix
                                                                     have q18 := And.left (And.right h)
                                                                     have q27 := @Wire.small G
                                                                     have q28 := @Wire.small G A
                                                                     exact fun (q1 : Probe) => have q26 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) =>
                                                                       have q7 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) I q2 :); have q8 := (Plot.app (Plot.app (@legal_splitSlot G q2) q7) (qi2 q2) :);
                                                                       have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q2.obj) => qi1) (plot_proof (fun (q9 : NSA.Obj.El q2.obj) => qi1)) :); have q12 := (fun
                                                                       (q11 : NSA.Obj.El q2.obj) => And.left (And.right h) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12 (plot_proof q12) :); have q14 := (Plot.app (qi2 q2)
                                                                       (plot_sigma_fst (Plot.app q13 q6)) :); have q15 := (Plot.app (@MatZ.legal_entry G q2) (Plot.app (@Wire.legal_ix G q2) q14) :); have q16 := (@legal_auto _ _ _
                                                                       (instAllLegalEl (GermKit.U.standard Type)) A.ix q2 :); have q19 := (fun (q17 : NSA.Obj.El q2.obj) => @Wire.small G (W (splitSlot W q18 (q4 q17)).fst) :);
                                                                       have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q15 q16) q19 (@plot_proof q2 _ q19) :); have q22 := (plot_proof (fun (q21 : NSA.Obj.El q2.obj) => @Wire.small G A) :);
                                                                       have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 (fun (q21 : NSA.Obj.El q2.obj) => @Wire.small G A) q22 :); have q24 := (Plot.app (this q2) (plot_sigma_fst
                                                                       (Plot.app q13 q6)) :); (Plot.app (Plot.app q23 q24) (plot_sigma_snd (Plot.app q13 q6)) :) :);
                                                                       (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => NSA.Obj.El A.ix → Integer G) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (internalSpace Dyn)) (fun i =>
                                                                          instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i z => (f (splitSlot W q18 z).fst).entry (splitSlot W q18 z).snd) q26 :))⟩
  else 0

def diag (I : NSA.Obj.{0}) (A : Wire G) : Arr A (pi (fun _ : I => A)) :=
  tuple (fun _ => id A)

/-- Subtotal over an internal set of indices; `subtotal_copy` describes entries
  (small arity). -/
def subtotal (A : Wire G) (p : IPred I) : Arr (pi (fun _ : I => A)) A :=
  (tuple (fun i => if i ∈ p then id A else 0)).transpose

theorem legal_eval : Legal (fun I [G.Small I] => @eval G I) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → Wire G), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i)), Plot x_3 → Plot fun i => eval (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun
    fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j => x_2
    (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun T I hI m hm W hW i hi => (?_ : Plot fun i_1 => eval (W i_1) (i i_1))
  simp only [eval,dif_pos (And.intro (m _) (hW.legal _))]
  exact Plot.app
          (Plot.app
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (MatZ.legal_pick T) (Plot.app (Wire.legal_ix T) (Plot.app hW hi)))
                  (Plot.app (Wire.legal_ix T)
                    (Plot.app
                      (Plot.app (Plot.app (legal_pi T) hI) (plot_proof fun (i : NSA.Obj.El ↑T) => m i))
                      hW)))
                (plot_proof fun (i_1 : NSA.Obj.El ↑T) =>
                  (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) (i : NSA.Obj.El I) => (W i).small)
                    (W i_1) (i i_1)))
              (plot_proof fun (i : NSA.Obj.El ↑T) =>
                (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) => (pi W).small) (W i)))
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Plot.app (legal_slot T) hI) hW)
                  (plot_proof fun (i : NSA.Obj.El ↑T) =>
                    (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G)
                          (h : Scale.Small G I ∧ Legal W) =>
                        h.left)
                      (W i)
                      (Eq.mpr_prop (Eq.refl (Scale.Small G (I i) ∧ Legal (W i))) ⟨m i, Plot.legal hW i⟩)))
                (plot_proof fun (i : NSA.Obj.El ↑T) =>
                  (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) (h : Scale.Small G I ∧ Legal W) =>
                      h.right)
                    (W i)
                    (Eq.mpr_prop (Eq.refl (Scale.Small G (I i) ∧ Legal (W i))) ⟨m i, Plot.legal hW i⟩)))
              hi))
          (plot_proof fun (i_1 : NSA.Obj.El ↑T) =>
            (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) (i : NSA.Obj.El I)
                  (h : Scale.Small G I ∧ Legal W) (this : Legal W) =>
                (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) (i : NSA.Obj.El I)
                      (h : Scale.Small G I ∧ Legal W) (this : Scale.Small G I) (this_1 : Legal W)
                      (I_1 : Probe) =>
                    Plot.app
                      (Plot.app
                        (Plot.app (Plot.app (Plot.app (legal_slot I_1) (legal_auto I I_1)) (this_1 I_1))
                          (plot_proof fun (i : NSA.Obj.El ↑I_1) => this))
                        (plot_proof fun (i : NSA.Obj.El ↑I_1) => h.right))
                      (legal_auto i I_1))
                  W i h h.left this)
              (W i_1) (i i_1)
              (Eq.mpr_prop (Eq.refl (Scale.Small G (I i_1) ∧ Legal (W i_1))) ⟨m i_1, Plot.legal hW i_1⟩)
              ((fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) (h : Scale.Small G I ∧ Legal W) =>
                  h.right)
                (W i_1)
                (Eq.mpr_prop (Eq.refl (Scale.Small G (I i_1) ∧ Legal (W i_1))) ⟨m i_1, Plot.legal hW i_1⟩)))

set_option maxRecDepth 100000 in
theorem legal_tuple : Legal (fun I [G.Small I] => @tuple G I) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → Wire G), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → Wire G), Plot x_3 → ∀ (x_4 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → Arr (x_2 i) (x_3 i i_1)), Plot x_4 → Plot fun i => tuple (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun
    fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)
    (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j))
    (Plot.reindex a_3 r_3) x_4 a_4
  refine fun T I hI m hm A hA W hW f hf => (?_ : Plot fun i => tuple (f i))
  simp only [tuple,dif_pos (And.intro (m _) (And.intro (hW.legal _) (hf.legal _)))]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_pi G T) hI) m (plot_proof (fun (q1 : NSA.Obj.El T.obj) => m q1))
   have q3 := Plot.app (@MatZ.legal_mk G T) (Plot.app (@Wire.legal_ix G T) (Plot.app q2 hW))
   have q5 := fun (q4 : NSA.Obj.El T.obj) => @Wire.small G (pi (W q4))
   have q6 := @Plot.app _ _ _ _ _ _ _ _ (Plot.app q3 (Plot.app (@Wire.legal_ix G T) hA)) q5 (plot_proof q5)
   have q8 := fun (q7 : NSA.Obj.El T.obj) => @Wire.small G (A q7)
   let q13 := internalSpace Dyn
   have q46 := fun (q9 : Probe) (q10 : NSA.Obj.El (NSA.Arr q9.obj T.obj)) (q11 : (j : NSA.Obj.El q9.obj) → NSA.Obj.El (pi (W (ieval q10 j))).ix) (q12 : Plot q11) => have q14 := (Plot.app (@legal_ieval_const q9.obj T.obj q10 q9)
     (plot_id q9) :); have q15 := (Plot.app (@legal_splitSlot G q9) (Plot.app (Plot.asLegal hI q9) q14) :); have q19 := (fun (q16 : NSA.Obj.El q9.obj) => have q17 := (And.intro (Plot.legal hW (ieval q10 q16)) (Plot.legal hf
     (ieval q10 q16)) :); have q18 := (Eq.mpr_prop rfl (And.intro (m (ieval q10 q16)) q17) :); (And.left q18 :) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q15 (Plot.app (Plot.asLegal hW q9) q14)) q19 (plot_proof q19) :);
     have q24 := (fun (q21 : NSA.Obj.El q9.obj) => have q22 := (And.intro (Plot.legal hW (ieval q10 q21)) (Plot.legal hf (ieval q10 q21)) :); have q23 := (Eq.mpr_prop rfl (And.intro (m (ieval q10 q21)) q22) :); (And.left
     (And.right q23) :) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q20 q24 (plot_proof q24) :); have q26 := (Plot.app (Plot.app (Plot.asLegal hW q9) q14) (plot_sigma_fst (Plot.app q25 q12)) :); have q27 := (Plot.app (@MatZ.legal_entry G q9)
     (Plot.app (@Wire.legal_ix G q9) q26) :); have q28 := (Plot.app (@Wire.legal_ix G q9) (Plot.app (Plot.asLegal hA q9) q14) :); have q38 := (fun (q35 : NSA.Obj.El q9.obj) => have q36 := (And.intro (Plot.legal hW (ieval q10 q35))
     (Plot.legal hf (ieval q10 q35)) :); have q37 := (Eq.mpr_prop rfl (And.intro (m (ieval q10 q35)) q36) :); (And.left (And.right q37) :) :);
     have q39 : (∀ (q29 : NSA.Obj.El q9.obj), Scale.Small G (W (ieval q10 q29) (splitSlot (W (ieval q10 q29)) (q38 q29) (q11 q29)).fst).ix) := (fun (q29 : NSA.Obj.El q9.obj) => let q30 := (ieval q10 q29 :); have q31 := (And.intro
     (@Plot.legal T _ _ _ W hW q30) (@Plot.legal T _ _ _ f hf q30) :); have q32 := (And.left (Eq.mpr_prop rfl (And.intro (m q30) q31)) :); have q33 := (And.left (@And.right _ _ (Eq.mpr_prop rfl (And.intro (m q30) q31))) :); (@Wire.small G
     (W q30 (splitSlot (W q30) q33 (q11 q29)).fst) :) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q27 q28) q39 (@plot_proof q9 _ q39) :); have q42 := (fun (q41 : NSA.Obj.El q9.obj) => @Wire.small G (A (ieval q10 q41)) :);
     have q43 := (@Plot.app _ _ _ _ _ _ _ _ q40 q42 (plot_proof q42) :); have q44 := (Plot.app (Plot.app (Plot.asLegal hf q9) q14) (plot_sigma_fst (Plot.app q25 q12)) :); (Plot.app (Plot.app q43 q44) (@plot_sigma_snd q9 _ q13 q13 _ _ _ _
     (Plot.app q25 q12)) :)
   have q50 := fun (q47 : NSA.Obj.El T.obj) => have q48 := (And.intro (@Plot.legal T _ _ _ W hW q47) (@Plot.legal T _ _ _ f hf q47) :); (And.left (Eq.mpr_prop rfl (And.intro (m q47) q48)) :)
   have q54 := fun (q51 : NSA.Obj.El T.obj) => have q52 := (And.intro (@Plot.legal T _ _ _ W hW q51) (@Plot.legal T _ _ _ f hf q51) :); have q53 := (And.right (Eq.mpr_prop rfl (And.intro (m q51) q52)) :); (And.left q53 :)
   have q62 := fun (q55 : NSA.Obj.El T.obj) (q56 : NSA.Obj.El (pi (W q55)).ix) => have q57 := (And.intro (@Plot.legal T _ _ _ W hW q55) (@Plot.legal T _ _ _ f hf q55) :); have q58 := (And.left (Eq.mpr_prop rfl (And.intro (m q55) q57)) :);
     have q59 := (And.right (Eq.mpr_prop rfl (And.intro (m q55) q57)) :); have q60 := (And.left q59 :); (@Wire.small G (W q55 (splitSlot (W q55) q60 q56).fst) :)
   have q63 := @Wire.small G
   have q64 := @plot_fun T (fun i => NSA.Obj.El (pi (W i)).ix) (fun i x => NSA.Obj.El (A i).ix → Integer G) q13 (Space.hom q13 q13) (fun i => instLawElInternalSpaceDyn (pi (W i)).ix) (fun i x => instLawForallHom) (fun i z => (f i (splitSlot
     (W i) (q54 i) z).fst).entry (splitSlot (W i) (q54 i) z).snd) q46
   have q65 := Plot.app (@Plot.app _ _ _ _ _ _ _ _ q6 q8 (plot_proof q8)) q64
   have q109 := fun (q106 : NSA.Obj.El T.obj) => have q107 := (And.intro (@Plot.legal T _ _ _ W hW q106) (@Plot.legal T _ _ _ f hf q106) :); have q108 := (And.right (Eq.mpr_prop rfl (And.intro (m q106) q107)) :); (And.left q108 :)
   have q117 := fun (q110 : NSA.Obj.El T.obj) (q111 : NSA.Obj.El (pi (W q110)).ix) => have q112 := (m q110 :); have q113 := (And.intro (@Plot.legal T _ _ _ W hW q110) (@Plot.legal T _ _ _ f hf q110) :); have q114 := (And.right
     (Eq.mpr_prop rfl (And.intro q112 q113)) :); have q115 := (And.left q114 :); (@Wire.small G (W q110 (splitSlot (W q110) q115 q111).fst) :)
   have q118 : (∀ (q66 : NSA.Obj.El T.obj) (q67 : Probe), Plot fun (i : NSA.Obj.El q67.obj) (z : NSA.Obj.El (pi (W q66)).ix) => (f q66 (splitSlot (W q66) (q109 q66) z).fst).entry (splitSlot (W q66) (q109 q66) z).snd) := fun
     (q66 : NSA.Obj.El T.obj) => let q71 := ((pi (W q66)).ix :); have q73 := (And.intro (@Plot.legal T _ _ _ W hW q66) (@Plot.legal T _ _ _ f hf q66) :); have q74 := (And.right (Eq.mpr_prop rfl (And.intro (m q66) q73)) :);
     have q78 := (And.left (Eq.mpr_prop rfl (And.intro (m q66) q73)) :); have q88 := (And.left (@Eq.mpr_prop _ _ rfl (And.intro (m q66) q73)) :); have q89 := (And.right (@Eq.mpr_prop _ _ rfl (And.intro (m q66) q73)) :);
     have q90 := (And.left q89 :); have q102 := (fun (q100 : NSA.Obj.El q71) => @Wire.small G (W q66 (splitSlot (W q66) q90 q100).fst) :); have q103 := (@Wire.small G (A q66) :);
     (fun (q67 : Probe) => have q99 := (fun (q68 : Probe) (q69 : NSA.Obj.El (NSA.Arr q68.obj q67.obj)) (q70 : NSA.Obj.El q68.obj → NSA.Obj.El q71) (q72 : Plot q70) => have q75 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type))
        (I q66) q68 :); have q76 := (Plot.app (Plot.app (@legal_splitSlot G q68) q75) (And.left q74 q68) :); have q79 := (plot_proof (fun (q77 : NSA.Obj.El q68.obj) => q78) :); have q80 := (@Plot.app _ _ _ _ _ _ _ _ q76 (fun
        (q77 : NSA.Obj.El q68.obj) => q78) q79 :); have q82 := (plot_proof (fun (q81 : NSA.Obj.El q68.obj) => And.left q74) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ q80 (fun (q81 : NSA.Obj.El q68.obj) => And.left q74) q82 :);
        have q84 := (Plot.app (And.left q74 q68) (plot_sigma_fst (Plot.app q83 q72)) :); have q85 := (Plot.app (@MatZ.legal_entry G q68) (Plot.app (@Wire.legal_ix G q68) q84) :); have q86 := (@legal_auto _ _ _ (instAllLegalEl
        (GermKit.U.standard Type)) ((A q66).ix) q68 :); have q92 := (fun (q87 : NSA.Obj.El q68.obj) => @Wire.small G (W q66 (splitSlot (W q66) q90 (q70 q87)).fst) :); have q93 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q85 q86) q92
        (@plot_proof q68 _ q92) :); have q95 := (fun (q94 : NSA.Obj.El q68.obj) => @Wire.small G (A q66) :); have q96 := (@Plot.app _ _ _ _ _ _ _ _ q93 q95 (plot_proof q95) :); have q97 := (Plot.app (And.right q74 q68) (plot_sigma_fst
        (Plot.app q83 q72)) :); (Plot.app (Plot.app q96 q97) (@plot_sigma_snd q68 _ q13 q13 _ _ _ _ (Plot.app q83 q72)) :) :);
        (@plot_fun q67 (fun i => NSA.Obj.El q71) (fun i x => NSA.Obj.El (A q66).ix → Integer G) q13 (Space.hom q13 q13) (fun i => instLawElInternalSpaceDyn q71) (fun i x => instLawForallHom) (fun i z => (f q66 (splitSlot
           (W q66) q90 z).fst).entry (splitSlot (W q66) q90 z).snd) q99 :) :)
   exact @Plot.app _ _ _ _ _ _ _ _ q65 q118 (@plot_proof T _ q118))

theorem legal_single : Legal (fun I [G.Small I] => @single G I) := by unfold single; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (NSA.Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                                        (r : NSA.Obj.El (NSA.Arr ↑J_1 ↑J)) (x_1 : ∀ (j : NSA.Obj.El ↑J_1), Scale.Small G (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El
                                                                        (NSA.Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → NSA.Obj.El (x (ieval r (ieval r_1 j))) → Wire G) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El
                                                                        (NSA.Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) (a_3 : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app
                                                                        (Plot.app (MatZ.legal_transpose J_3) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                        (plot_id J_3))) a_3))) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.app (Plot.app (legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3)
                                                                        (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun (i : NSA.Obj.El ↑J_3) => x_1 (ieval r_1 (ieval r_2 i))))
                                                                        (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun (i : NSA.Obj.El ↑J_3) =>
                                                                        (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) (i : NSA.Obj.El I) => (W i).small) (x_2 (ieval r_2 i)) (x_3 i))) (plot_proof fun (i : NSA.Obj.El ↑J_3) =>
                                                                        (fun {G : Scale} {I : Obj} (W : NSA.Obj.El I → Wire G) => (pi W).small) (x_2 (ieval r_2 i)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_3) (Plot.app
  (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun (i : NSA.Obj.El ↑J_3) => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app
  (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)

theorem legal_diag : Legal (fun I [G.Small I] => @diag G I) := by unfold diag; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                                    (legal_tuple J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1
                                                                    (ieval r_1 i))) a_2) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_fun fun J_3 r_2 x_3 a =>
  Plot.app (legal_id J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))

set_option maxRecDepth 100000 in
theorem legal_subtotal : Legal (fun I [G.Small I] => @subtotal G I) := by unfold subtotal; (set_option backward.isDefEq.respectTransparency false in
                                                                                                     let q18 := internalSpace Dyn
                                                                                                     have q67 := @Wire.small G
                                                                                                     have q73 := fun {q70 : Obj} (q71 : Wire G) => @Wire.small G (pi fun (i : NSA.Obj.El q70) => q71)
                                                                                                     let q78 := Space.hom (internalSpace Dyn) (Space.hom q18 q18)
                                                                                                     exact fun (q1 : Probe) => have q80 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj))
                                                                                                       (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q77 := (fun (q6 : Probe) (q7 : NSA.Obj.El (NSA.Arr q6.obj q2.obj))
                                                                                                       (q8 : ∀ (j : NSA.Obj.El q6.obj), Scale.Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q75 := (fun (q10 : Probe) (q11 : NSA.Obj.El
                                                                                                       (NSA.Arr q10.obj q6.obj)) (q12 : NSA.Obj.El q10.obj → Wire G) (q13 : Plot q12) => have q69 := (fun (q14 : Probe) (q15 : NSA.Obj.El
                                                                                                       (NSA.Arr q14.obj q10.obj)) (q16 : (j : NSA.Obj.El q14.obj) → NSA.Obj.El (IPred (q4 (ieval q7 (ieval q11 (ieval q15 j))))))
                                                                                                       (q17 : Plot q16) => have q19 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q14) (plot_id q14) :); have q20 := (Plot.app
                                                                                                       (@legal_ieval_const q10.obj q6.obj q11 q14) q19 :); have q21 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q14) q20 :);
                                                                                                       have q22 := (Plot.app (@legal_pi G q14) (Plot.app (Plot.asLegal q5 q14) q21) :); have q24 := (fun (q23 : NSA.Obj.El q14.obj) => q8
                                                                                                       (ieval q11 (ieval q15 q23)) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24 (@plot_proof q14 _ q24) :); have q32 := (fun (q26 : Probe)
                                                                                                       (q27 : NSA.Obj.El (NSA.Arr q26.obj q14.obj)) (q28 : (j : NSA.Obj.El q26.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15
                                                                                                       (ieval q27 j)))))) (q29 : Plot q28) => have q30 := (Plot.app (@legal_ieval_const q26.obj q14.obj q27 q26) (plot_id q26) :);
                                                                                                       have q31 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q26) q30 :); (Plot.app (Plot.asLegal q13 q26) q31 :) :);
                                                                                                       have q33 := (@plot_fun q14 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 i))))) (fun i x => Wire G) q18 (internalSpace Dyn)
                                                                                                       (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 i))))) (fun i x => instLawWireInternalSpaceDyn) (fun i i_1 => q12
                                                                                                       (ieval q15 i)) q32 :); have q34 := (Plot.app (@Wire.legal_ix G q14) (Plot.app q25 q33) :); have q35 := (Plot.app (@Wire.legal_ix G q14)
                                                                                                       (Plot.app (Plot.asLegal q13 q14) q19) :); have q36 := (Plot.app (Plot.app (@MatZ.legal_transpose G q14) q34) q35 :); have q39 := (fun
                                                                                                       (q37 : NSA.Obj.El q14.obj) => @Wire.small G (pi fun (i : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 q37))))) => q12
                                                                                                       (ieval q15 q37)) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ q36 q39 (@plot_proof q14 _ q39) :); have q42 := (fun
                                                                                                       (q41 : NSA.Obj.El q14.obj) => @Wire.small G (q12 (ieval q15 q41)) :); have q43 := (@Plot.app _ _ _ _ _ _ _ _ q40 q42 (plot_proof q42) :);
                                                                                                       have q44 := (Plot.app (@legal_tuple G q14) (Plot.app (Plot.asLegal q5 q14) q21) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ q44 q24
                                                                                                       (@plot_proof q14 _ q24) :); have q46 := (Plot.app q45 (Plot.app (Plot.asLegal q13 q14) q19) :); have q66 := (fun (q47 : Probe)
                                                                                                       (q48 : NSA.Obj.El (NSA.Arr q47.obj q14.obj)) (q49 : (j : NSA.Obj.El q47.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15
                                                                                                       (ieval q48 j)))))) (q50 : Plot q49) => have q51 := (Plot.app (@legal_ieval_const q47.obj q14.obj q48 q47) (plot_id q47) :);
                                                                                                       have q52 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q47) q51 :); have q53 := (Plot.app
                                                                                                       (@legal_ieval_const q10.obj q6.obj q11 q47) q52 :); have q54 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q47) q53 :);
                                                                                                       have q55 := (Plot.app (legal_ieval q47) (Plot.app (Plot.asLegal q5 q47) q54) :); have q56 := (@legal_auto _ _ _ (instAllLegalEl
                                                                                                       (GermKit.U.standard Type)) (fixed Prop) q47 :); have q57 := (Plot.app (Plot.app q55 q56) (Plot.app (Plot.asLegal q17 q47) q51) :);
                                                                                                       have q58 := (Plot.app (@legal_id G q47) (Plot.app (Plot.asLegal q13 q47) q52) :); have q59 := (Plot.app (@Wire.legal_ix G q47) (Plot.app
                                                                                                       (Plot.asLegal q13 q47) q52) :); have q60 := (Plot.app (Plot.app (@MatZ.legal_zero G q47) q59) q59 :); have q62 := (fun
                                                                                                       (q61 : NSA.Obj.El q47.obj) => @Wire.small G (q12 (ieval q15 (ieval q48 q61))) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 q62
                                                                                                       (@plot_proof q47 _ q62) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q63 q62 (@plot_proof q47 _ q62) :); (plot_ite (Plot.app
                                                                                                       (legal_truth q47) (Plot.app q57 q50)) q58 q64 :) :); have q68 := (@plot_fun q14 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11
                                                                                                       (ieval q15 i))))) (fun i x => Arr (q12 (ieval q15 i)) (q12 (ieval q15 i))) q18 q18 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                                                                                                       (ieval q11 (ieval q15 i))))) (fun i x => MatZ.instLawInternalSpaceDyn) (fun i i_1 => if i_1 ∈ q16 i then id (q12
                                                                                                       (ieval q15 i)) else 0) q66 :); (Plot.app q43 (Plot.app (Plot.app q46 q33) q68) :) :); (@plot_fun q10 (fun i => NSA.Obj.El (IPred (q4
                                                                                                       (ieval q7 (ieval q11 i))))) (fun (i : NSA.Obj.El q10.obj) (x : NSA.Obj.El (IPred (q4 (ieval q7 (ieval q11 i))))) => MatZ G (q12 i).ix (pi
                                                                                                       fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) => q12 i).ix) q18 q18 (fun i => instLawElInternalSpaceDyn (IPred (q4 (ieval q7
                                                                                                       (ieval q11 i))))) (fun i x => MatZ.instLawInternalSpaceDyn) (fun i p => MatZ.transpose (tuple fun i_1 => if i_1 ∈ p then id
                                                                                                       (q12 i) else 0)) q69 :) :); (@plot_fun q6 (fun i => Wire G) (fun (i : NSA.Obj.El q6.obj) (x : Wire G) => NSA.Obj.El (IPred (q4
                                                                                                       (ieval q7 i))) → MatZ G x.ix (pi fun (i : NSA.Obj.El (q4 (ieval q7 i))) => x).ix) (internalSpace Dyn) (Space.hom q18 q18) (fun i =>
                                                                                                       instLawWireInternalSpaceDyn) (fun i x => instLawForallHom) (fun i A p => MatZ.transpose (tuple fun i_1 =>
                                                                                                       if i_1 ∈ p then id A else 0)) q75 :) :); (@plot_fun q2 (fun i => Scale.Small G (q4 i)) (fun (i : NSA.Obj.El q2.obj) (x : Scale.Small G
                                                                                                       (q4 i)) => (A : Wire G) → NSA.Obj.El (IPred (q4 i)) → MatZ G A.ix (pi fun (i : NSA.Obj.El (q4 i)) => A).ix) (trivialSpace Unit) q78
                                                                                                       (fun i => instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4 i)] A p =>
                                                                                                       MatZ.transpose (tuple fun i_1 => if i_1 ∈ p then id A else 0)) q77 :) :);
                                                                                                       (@plot_fun q1 (fun i => Obj) (fun (i : NSA.Obj.El q1.obj) (x : Obj) => [Scale.Small G x] → (A : Wire G) → NSA.Obj.El
                                                                                                          (IPred x) → MatZ G A.ix (pi fun (i : NSA.Obj.El x) => A).ix) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q78) (fun i =>
                                                                                                          instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I [Scale.Small G I] A p => MatZ.transpose
                                                                                                          (tuple fun i => if i ∈ p then id A else 0)) q80 :))

variable [G.Small I] {A B : Wire G} {W : I → Wire G}

theorem eval_eq_pick (h : Legal W) (i : I) :
    eval W i = MatZ.pick G (slot W h i) (by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_slot I_1) (legal_auto I I_1)) (h I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_proof fun i => h))
                                              (legal_auto i I_1)) := by
  rw [eval,dif_pos ⟨inferInstance,h⟩]

theorem tuple_slot (h : Legal W) {f : ∀ i, Arr A (W i)}
    (hf : Legal f) (i : I) (j k) :
    tuple f (slot W h i j) k = f i j k := by
  rw [tuple,dif_pos ⟨inferInstance,h,hf⟩]
  exact congrArg (fun x : Σ i, (W i).ix => f x.1 x.2 k) (splitSlot_slot W h i j)

theorem eval_tuple {f : ∀ i, Arr A (W i)} {i : I}
    (h : Legal W) (hf : Legal f) :
    (eval W i).comp (tuple f) = f i := by
  refine MatZ.eq_of_entries fun j k => ?_
  rw [eval_eq_pick h,MatZ.pick_comp_entry,tuple_slot h hf]

theorem eval_single_self (h : Legal W) (i : I) :
    (eval W i).comp (single W i) = id _ := by
  refine MatZ.eq_of_entries fun j k => ?_
  simp [single,eval_eq_pick h,id]

theorem eval_single_ne (h : Legal W) {i j : I} (ne : j ≠ i) :
    (eval W j).comp (single W i) = 0 := by
  refine MatZ.eq_of_entries fun _ _ => ?_
  simp [single,eval_eq_pick h,slot_ne _ _ ne]

abbrev copy (A : Wire G) (i : I) := slot (fun _ => A) (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J) i

theorem subtotal_copy (p : IPred I) (j) (i : I) (k) :
    subtotal A p j (copy A i k) = if i ∈ p ∧ k = j then 1 else 0 := by
  rw [subtotal,MatZ.transpose_entry,copy,tuple_slot _ (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) a)) (legal_auto (id A) J) (legal_auto 0 J))]
  by_cases h : i ∈ p <;> simp [h,id]

theorem subtotal_empty :
    subtotal (I := I) A IPred.emptyP = 0 := by
  refine MatZ.eq_of_entries fun j z => ?_
  obtain ⟨i,k,rfl⟩ := slot_cases _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J) z
  rw [subtotal_copy]; simp

theorem subtotal_plus (A : Wire G) {p : IPred I} {i : I} (hi : i ∉ p) :
    subtotal A (IPred.plus i p) = eval (fun _ => A) i + subtotal A p := by
  refine MatZ.eq_of_entries fun j z => ?_
  obtain ⟨i',k,rfl⟩ := slot_cases _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J) z
  rw [MatZ.add_entry,subtotal_copy,subtotal_copy,eval_eq_pick (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J),MatZ.pick_entry]
  by_cases h : i' = i
  · subst i'; simp [hi,eq_comm]
  · rw [if_neg (slot_ne _ _ (Ne.symm h) _ _)]
    simp [h]

abbrev codiag (I : NSA.Obj.{0}) (A : Wire G) := subtotal (I := I) A IPred.fullP

theorem codiag_copy (j) (i : I) (k) :
    codiag I A j (copy A i k) = if j = k then 1 else 0 := by
  rw [subtotal_copy]; simp [eq_comm]

theorem codiag_single (A : Wire G) (i : I) :
    (codiag I A).comp (single (fun _ => A) i) = id _ := by
  refine MatZ.eq_of_entries fun j k => ?_
  rw [single,eval_eq_pick (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J),MatZ.comp_pick_transpose_entry,codiag_copy,id,MatZ.id_entry]

theorem block_copy (f : Arr A B) (i i' : I) (j k) :
    tuple (W := fun _ => B) (fun i => f.comp (eval (fun _ => A) i))
      (copy B i' j) (copy A i k) = if i' = i then f j k else 0 := by
  rw [tuple_slot _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_comp J) (legal_auto B.ix J)) (legal_auto A.ix J)) (legal_auto (pi fun x => A).ix J))
                         (plot_proof fun i => B.small)) (plot_proof fun i => A.small)) (plot_proof fun i => (pi fun x => A).small)) (legal_auto f J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J) (legal_auto I J)) (plot_proof
    fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => legal_auto A J_1)) a)),eval_eq_pick (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J),MatZ.comp_entry,
    Integer.sum_eq_single k _ _ _]
  · rw [MatZ.pick_entry]
    by_cases h : i' = i
    · subst i'; simp [copy]
    · rw [if_neg (slot_ne _ _ h _ _),mul_zero,if_neg h]
  · intro k' hk
    rw [MatZ.pick_entry,if_neg,mul_zero]
    by_cases h : i' = i
    · subst i'; exact mt (slot_inj ..).mp hk
    · exact slot_ne _ _ h _ _
  · exact fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (NSA.Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El A.ix) (a : Plot x) => Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto B.ix J)) (legal_auto A.ix J)) (plot_proof fun (i : NSA.Obj.El ↑J) => B.small)) (plot_proof fun (i : NSA.Obj.El ↑J) => A.small)) (legal_auto f J)) (legal_auto j J)) a)) (Plot.app
    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto A.ix J)) (legal_auto (pi fun (x : NSA.Obj.El I) => A).ix J)) (plot_proof fun (i : NSA.Obj.El ↑J) => A.small)) (plot_proof fun
    (i : NSA.Obj.El ↑J) => (pi fun (x : NSA.Obj.El I) => A).small)) (legal_auto (MatZ.pick G (slot (fun (x : NSA.Obj.El I) => A) (fun (I_2 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (NSA.Arr ↑J ↑I_2))
    (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => legal_auto A J) i') ((fun {G : Scale} {I : Obj} [inst : Scale.Small G I] {W : NSA.Obj.El I → Wire G} (h : Legal W) (i : NSA.Obj.El I) (I_2 : Probe) => Plot.app (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_slot I_2) (legal_auto I I_2)) (h I_2)) (plot_proof fun (i : NSA.Obj.El ↑I_2) => inst)) (plot_proof fun (i : NSA.Obj.El ↑I_2) => h)) (legal_auto i I_2)) (fun (I_2 : Probe) => plot_fun fun (J : Probe)
    (r : NSA.Obj.El (NSA.Arr ↑J ↑I_2)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => legal_auto A J) i')) J)) a) (legal_auto (copy A i k) J))

theorem comp_codiag (f : Arr A B) :
    f.comp (codiag I A) =
      (codiag I B).comp (tuple (fun i => f.comp (eval (fun _ => A) i))) := by
  refine MatZ.eq_of_entries fun j z => ?_
  obtain ⟨i,k,rfl⟩ := slot_cases _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto A J) z
  trans f j k
  · rw [MatZ.comp_entry,Integer.sum_eq_single k _ _ _,codiag_copy,if_pos rfl,mul_one]
    · intro k' h; rw [codiag_copy,if_neg h,mul_zero]
    · exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto B.ix J)) (legal_auto A.ix J)) (plot_proof
        fun i => B.small)) (plot_proof fun i => A.small)) (legal_auto f J)) (legal_auto j J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto A.ix J)) (legal_auto (pi fun x =>
      A).ix J)) (plot_proof fun i => A.small)) (plot_proof fun i => (pi fun x => A).small)) (legal_auto (codiag I A) J)) a) (legal_auto (slot (fun x => A) (fun I_2 => plot_fun fun J r x a => legal_auto A J) i k) J))
  · rw [MatZ.comp_entry,Integer.sum_eq_single (copy B i j) _ _ _,
      codiag_copy,if_pos rfl,one_mul,block_copy,if_pos rfl]
    · intro z h
      obtain ⟨i',j',rfl⟩ := slot_cases _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto B J) z
      rw [codiag_copy,block_copy]
      by_cases e : i' = i
      · subst i'; rw [if_neg (by rintro rfl; exact h rfl),zero_mul]
      · rw [if_neg e,mul_zero]
    · exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto B.ix J)) (legal_auto (pi fun x => B).ix J))
        (plot_proof fun i => B.small)) (plot_proof fun i => (pi fun x => B).small)) (legal_auto (codiag I B) J)) (legal_auto j J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto
      (pi fun x => B).ix J)) (legal_auto (pi fun x => A).ix J)) (plot_proof fun i => (pi fun x => B).small)) (plot_proof fun i => (pi fun x => A).small)) (legal_auto (tuple fun i => MatZ.comp f (eval (fun x => A) i)) J)) a) (legal_auto
      (slot (fun x => A) (fun I_2 => plot_fun fun J r x a => legal_auto A J) i k) J))

end Little
end OAI.NumberTheory.RankCircuits.HX
