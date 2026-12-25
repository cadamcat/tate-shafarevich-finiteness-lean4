-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Biprod

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Harp

/-- Small indices as wires. -/
structure Wire (G : Scale) where
  ix : NSA.Obj.{0}
  [small : G.Small ix]

attribute [instance] Wire.small

instance : Law (Wire G) (internalSpace Dyn.{1}) := Law.pull Wire.ix
instance : AllLegal (Wire G) := ⟨fun W => legal_all W.ix⟩

theorem Wire.legal_ix : Legal (@ix G) := by (suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Wire G), Plot x → Plot fun i => (x i).ix from fun I => plot_fun fun J r x a => h J x a; refine fun T W h => (?_ : Plot fun i => (W i).ix)); exact h
theorem Wire.legal_mk : Legal (@mk G) := by (suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj.{0}), Plot (α := fun i => Obj) (S := internalSpace Dyn) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot (α := fun i =>
                                               Scale.Small G (x i)) (S := trivialSpace Unit) x_1 → Plot (α := fun i => Wire G) (S := internalSpace Dyn) fun i => { ix := x i, small := x_1 i } from fun I => plot_fun (α := fun i => Obj)
                                               (β := fun i x => [small : Scale.Small G x] → Wire G) fun J r x a => plot_fun (α := fun i => Scale.Small G (x i)) (β := fun i x => Wire G) fun J_1 r x_1 a_1 => h J_1 (fun j => x (ieval r j))
                                               (Plot.reindex (α := fun i => Obj) a r) x_1 a_1; refine fun T I h m hm => (?_ : Plot (α := fun i => Wire G) (S := internalSpace Dyn) fun i => { ix := I i, small := m i })); exact h

def prod (A B : Wire G) : Wire G := ⟨UnionObj A.ix B.ix⟩
theorem legal_prod : Legal (@prod G) := by unfold prod; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Wire.legal_mk J_1) (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                             ρ.1.2 ⊕ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_1) (Plot.app
                                             (Wire.legal_ix J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Wire.legal_ix J_1) a_1)))) (plot_proof fun i => (fun {G} A B =>
  UnionObj.instSmall) (x (ieval r i)) (x_1 i))

section
variable (W : I → Wire G)

def pack : I ⟶ᵢ fixed Type := ipack fun i => (W i).ix

theorem pack_apply [G.Small I] (h : Legal W) (i) : pack W i = (W i).ix :=
  ipack_apply (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Wire.legal_ix J) (Plot.app (h J) a)) _

open Classical in
/-- Product wire. On small arities and legal wire families, `slot` and `splitSlot`
  identify its index set with the sigma type of the component index sets. -/
def pi : Wire G :=
  if h : G.Small I ∧ Legal W then
    haveI := h.1
    haveI : ∀ i, G.Small (pack W i) := fun i => by rw [pack_apply W h.2]; infer_instance
    ⟨ISigma (pack W)⟩
  else ⟨fixed Unit⟩

theorem pi_ix [G.Small I] (h : Legal W) : (pi W).ix = ISigma (pack W) := by
  rw [pi,dif_pos ⟨inferInstance,h⟩]

theorem legal_pack : Legal (fun I [G.Small I] => @pack G I) := by unfold pack; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_ipack (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                                    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto (fixed Type) J_2) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Wire.legal_ix J_3)
  (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a))

theorem legal_pi : Legal (fun I [G.Small I] => @pi G I) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (x i) → Wire G), Plot x_2 → Plot fun i => pi (x_2 i) from fun I =>
    plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun T I hI m hm W hW => (?_ : Plot fun i => pi (W i))
  change Plot (fun t => (pi (W t)).ix)
  simp_rw [pi_ix _ (hW.legal _)]
  exact Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun ρ => Sigma ρ.2)
          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Type)
            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty T) hI)
            (Plot.app (Plot.app (Plot.app (legal_pack T) hI) (plot_proof fun i => m i)) hW))

variable [G.Small I]

def slot (h : Legal W) (i : I) (j : (W i).ix) : (pi W).ix :=
  itransport _ _ (pi_ix W h).symm (ISigma.mk i (itransport _ _ (pack_apply W h i).symm j))

def splitSlot (h : Legal W) (z : (pi W).ix) : Σ i, (W i).ix :=
  let x := itransport _ _ (pi_ix W h) z
  ⟨ISigma.fst x, itransport _ _ (pack_apply W h _) (ISigma.snd x)⟩

theorem legal_slot : Legal (@slot G) := by unfold slot; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                                             (x_1 : (j : NSA.Obj.El ↑J_1) → NSA.Obj.El (x (ieval r j)) → Wire G) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : ∀ (j : NSA.Obj.El ↑J_2), Scale.Small G
                                             (x (ieval r (ieval r_1 j)))) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Legal (x_1 (ieval r_1 (ieval r_2 j))))
                                             (a_3 : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (Arr ↑J_4 ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))))
                                             (a_4 : Plot x_4) => plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (x_4
                                             (ieval r_4 j))).ix) (a_5 : Plot x_5) => Transfer.Prog.plot_read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) (fun
                                             (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => cast
                                             (itransport._proof_1 ρ) ρ.2) (Transfer.Prog.plot_push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) => ρ.1.1.2)
  (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 = ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
  (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) =>
  Sigma ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Type) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (legal_auto Transfer.Prog.empty J_5) (Plot.app
  (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
  (Plot.app (Plot.app (Plot.app (legal_pack J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun (i : NSA.Obj.El ↑J_5) => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5)))))))))) (Plot.app (Wire.legal_ix J_5) (Plot.app (Plot.app (Plot.app (legal_pi J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun (i : NSA.Obj.El ↑J_5) => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) × ρ.1.2 ρ.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) × ρ.1.2 ρ.2) => Sigma ρ.1.1.2) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) × ρ.1.2 ρ.2) => ⟨ρ.1.2, ρ.2⟩) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × ρ.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Type) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (legal_pack J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun (i : NSA.Obj.El ↑J_5) => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Transfer.Prog.plot_read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => cast (itransport._proof_1 ρ) ρ.2) (Transfer.Prog.plot_push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) => ρ.1.1.2) (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 = ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Wire.legal_ix J_5) (Plot.app
     (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app
     (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
    (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (legal_auto (fixed Type) J_5)) (Plot.app (Plot.app (Plot.app
    (legal_pack J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
    (plot_id J_5)))))))) (plot_proof fun (i : NSA.Obj.El ↑J_5) => x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
    (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) a_5)))))
set_option maxRecDepth 100000 in
theorem legal_splitSlot : Legal (@splitSlot G) := by unfold splitSlot; (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q10 := internalSpace Dyn
                                                                                 have q27 := @pi_ix G
                                                                                 have q90 := fun {q83 : Obj} (q84 : NSA.Obj.El q83 → Wire G) [q85 : Scale.Small G q83] (q86 : Legal q84) (q87 : NSA.Obj.El (pi q84).ix) =>
                                                                                   have q88 := (@pi_ix _ _ _ q85 q86 :); (@pack_apply _ _ _ q85 q86 (ISigma.fst (itransport (pi q84).ix (ISigma (pack q84)) q88 q87)) :)
                                                                                 let q100 := Space.hom q10 (Space.prod q10 q10)
                                                                                 let q103 := Space.hom (trivialSpace Unit) q100
                                                                                 let q106 := Space.hom (trivialSpace Unit) q103
                                                                                 exact fun (q1 : Probe) => have q108 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                                   have q105 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → NSA.Obj.El (q4 (ieval q7 j)) → Wire G) (q9 : Plot q8) =>
                                                                                   have q102 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q6.obj)) (q13 : ∀ (j : NSA.Obj.El q11.obj), Scale.Small G (q4 (ieval q7 (ieval q12 j))))
                                                                                   (q14 : Plot q13) => have q99 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : ∀ (j : NSA.Obj.El q15.obj), Legal (q8 (ieval q12
                                                                                   (ieval q16 j)))) (q18 : Plot q17) => have q96 := (fun (q92 : Probe) (q93 : NSA.Obj.El (Arr q92.obj q15.obj)) (q94 : NSA.Obj.El q92.obj) => @pi_ix _ _ _ (q13
                                                                                   (ieval q16 (ieval q93 q94))) (q17 (ieval q93 q94)) :);
                                                                                   have q97 : (∀ (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (pi (I := q4 (ieval q7 (ieval q12
                                                                                     (ieval q16 (ieval q20 j))))) (q8 (ieval q12 (ieval q16 (ieval q20 j))))).ix), Plot (α := fun (i : NSA.Obj.El q19.obj) => NSA.Obj.El (pi (I := q4 (ieval q7
                                                                                     (ieval q12 (ieval q16 (ieval q20 i))))) (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix) (S := q10) q21 → Plot (α := fun (i : NSA.Obj.El q19.obj) =>
                                                                                     (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))) × NSA.Obj.El (q8 (ieval q12 (ieval q16 (ieval q20 i))) i_1).ix)
                                                                                     (S := Space.prod q10 q10) fun (i : NSA.Obj.El q19.obj) => Sigma.mk (β := fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))) =>
                                                                                     NSA.Obj.El (q8 (ieval q12 (ieval q16 (ieval q20 i))) i_1).ix) ((fun (i : NSA.Obj.El q19.obj) => ISigma.fst (itransport (pi (I := q4 (ieval q7 (ieval q12
                                                                                     (ieval q16 (ieval q20 i))))) (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))) (pack (q8
                                                                                     (ieval q12 (ieval q16 (ieval q20 i)))))) (q96 q19 q20 i) (q21 i))) i) (itransport (ieval (pack (q8 (ieval q12 (ieval q16 (ieval q20 i))))) (ISigma.fst
                                                                                     (itransport (pi (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))) (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (I := q4 (ieval q7
                                                                                     (ieval q12 (ieval q16 (ieval q20 i))))) (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17
                                                                                     (ieval q20 i))) (q21 i)))) (q8 (ieval q12 (ieval q16 (ieval q20 i))) (ISigma.fst (itransport (pi (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))
                                                                                     (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))) (pack (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i))) (q21 i)))).ix (q90 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17
                                                                                     (ieval q20 i)) (q21 i)) (ISigma.snd (itransport (pi (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))) (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 i))))).ix (ISigma (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))) (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8
                                                                                     (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i))) (q21 i))) : NSA.Obj.El (q8 (ieval q12 (ieval q16 (ieval q20 i))) (ISigma.fst (itransport (pi
                                                                                     (I := q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i))))) (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (I := q4 (ieval q7 (ieval q12 (ieval q16
                                                                                     (ieval q20 i))))) (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i)))
                                                                                     (q21 i)))).ix)) := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj)) (q21 : (j : NSA.Obj.El q19.obj) → NSA.Obj.El (pi (q8 (ieval q12 (ieval q16
                                                                                   (ieval q20 j))))).ix) (q22 : Plot q21) =>
                                                                                   have q28 : (∀ (q23 : NSA.Obj.El q19.obj), Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × Sigma ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                                                                                     ρ.2.fst) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun ρ => Sigma ρ.2) (ISigma (pack (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 q23)))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Type) (Arr (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q23)))))
                                                                                     (fixed Type)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 (ieval q12 (ieval q16
                                                                                     (ieval q20 q23)))))) (pack (q8 (ieval q12 (ieval q16 (ieval q20 q23)))))) (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q23))))).ix (ISigma (pack
                                                                                     (q8 (ieval q12 (ieval q16 (ieval q20 q23)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 q23)))) (q17 (ieval q20 q23))) (q21 q23))) (q4 (ieval q7
                                                                                     (ieval q12 (ieval q16 (ieval q20 q23)))))) := (fun (q23 : NSA.Obj.El q19.obj) => let q24 := (q8 (ieval q12 (ieval q16 (ieval q20 q23))) :);
                                                                                   have q25 := (@pi_ix _ _ _ (q13 (ieval q16 (ieval q20 q23))) (q17 (ieval q20 q23)) :); (@ISigma.fst._proof_1 (q4 (ieval q7 (ieval q12 (ieval q16
                                                                                   (ieval q20 q23))))) (pack q24) (itransport (pi q24).ix (ISigma (pack q24)) q25 (q21 q23)) :) :); have q29 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                                   (Option Unit))) Transfer.Prog.empty q19 :); have q30 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q19) (plot_id q19) :); have q31 := (Plot.app
                                                                                   (@legal_ieval_const q15.obj q11.obj q16 q19) q30 :); have q32 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q19) q31 :); have q33 := (Plot.app
                                                                                   (@legal_ieval_const q6.obj q2.obj q7 q19) q32 :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => Type) q29 (Plot.app (Plot.asLegal q5 q19) q33) :);
                                                                                   have q35 := (Plot.app (@legal_pack G q19) (Plot.app (Plot.asLegal q5 q19) q33) :); have q37 := (fun (q36 : NSA.Obj.El q19.obj) => q13 (ieval q16
                                                                                   (ieval q20 q36)) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q35 q37 (@plot_proof q19 _ q37) :); have q39 := (Plot.app q38 (Plot.app
                                                                                   (Plot.asLegal q9 q19) q32) :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2 → Type) q34 q39 :); have q43 := (fun (q41 : NSA.Obj.El q19.obj) =>
                                                                                   have q42 := (@pi_ix _ _ _ (q13 (ieval q16 (ieval q20 q41))) (q17 (ieval q20 q41)) :); (itransport._proof_2 _ _ q42 (q21 q41) :) :); have q46 := (fun
                                                                                   (q44 : NSA.Obj.El q19.obj) => @pi_ix _ _ _ (q13 (ieval q16 (ieval q20 q44))) (q17 (ieval q20 q44)) :); have q47 := (Plot.app (@legal_pi G q19) (Plot.app
                                                                                   (Plot.asLegal q5 q19) q33) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ q47 q37 (@plot_proof q19 _ q37) :); have q49 := (Plot.app q48 (Plot.app
                                                                                   (Plot.asLegal q9 q19) q32) :); have q50 := (Transfer.Prog.plot_push _ (fun ρ => Type) q29 (Plot.app (@Wire.legal_ix G q19) q49) :);
                                                                                   have q51 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) q50
                                                                                   (@Transfer.Prog.plot_readType q19 _ _ _ q40) :); have q52 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => ρ.1.2 = ρ.2) _ _ q46 q51 :);
                                                                                   have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q52 q22 :); have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ => Sigma ρ.2) _ _ (fun i => itransport
                                                                                   (pi (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i))))
                                                                                   (q17 (ieval q20 i))) (q21 i)) q40 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q53) :); have q63 := (fun (q60 : NSA.Obj.El q19.obj) => have q61 := (@pi_ix _ _ _
                                                                                   (q13 (ieval q16 (ieval q20 q60))) (q17 (ieval q20 q60)) :); (@pack_apply _ _ _ (q13 (ieval q16 (ieval q20 q60))) (q17 (ieval q20 q60)) (ISigma.fst
                                                                                   (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q60))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q60)))))) q61 (q21 q60))) :) :);
                                                                                   have q64 : (∀ (q55 : NSA.Obj.El q19.obj), Transfer.Prog.Fits ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) (fun
                                                                                     (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => ρ.1.1.2) (fun
                                                                                     (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) × ρ.1.1.2) => cast (itransport._proof_1 ρ) ρ.2)
                                                                                     (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // ρ.1.2 = ρ.2 }) =>
                                                                                     ρ.1.1.2) (ieval (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55))))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q55))))).ix (ISigma
                                                                                     (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55)))))) (q46 q55) (q21 q55)))) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
                                                                                     (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 = ρ.2) (ieval (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55))))) (ISigma.fst (itransport (pi (q8
                                                                                     (ieval q12 (ieval q16 (ieval q20 q55))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55)))))) (q46 q55) (q21 q55))) = (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 q55))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q55))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55))))))
                                                                                     (q46 q55) (q21 q55)))).ix) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                                                     (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ieval (pack (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 q55))))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q55))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 q55)))))) (q46 q55) (q21 q55))))) (q8 (ieval q12 (ieval q16 (ieval q20 q55))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 q55))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55)))))) (q46 q55) (q21 q55)))).ix) (q63 q55)) (ISigma.snd (itransport (pi (q8
                                                                                     (ieval q12 (ieval q16 (ieval q20 q55))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55)))))) (q46 q55) (q21 q55)))) (q8 (ieval q12 (ieval q16
                                                                                     (ieval q20 q55))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q55))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q55))))))
                                                                                     (q46 q55) (q21 q55)))).ix) := (fun (q55 : NSA.Obj.El q19.obj) => let q56 := (q8 (ieval q12 (ieval q16 (ieval q20 q55))) :); have q57 := (@pi_ix _ _ _ (q13
                                                                                   (ieval q16 (ieval q20 q55))) (q17 (ieval q20 q55)) :); let q58 := (itransport (pi q56).ix (ISigma (pack q56)) q57 (q21 q55) :);
                                                                                   have q59 := (@pack_apply _ _ _ (q13 (ieval q16 (ieval q20 q55))) (q17 (ieval q20 q55)) (ISigma.fst q58) :); (itransport._proof_2 _ _ q59
                                                                                   (ISigma.snd q58) :) :); have q69 : (∀ (q65 : NSA.Obj.El q19.obj), ieval (pack (q8 (ieval q12 (ieval q16 (ieval q20 q65))))) (ISigma.fst (itransport (pi (q8
                                                                                                             (ieval q12 (ieval q16 (ieval q20 q65))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q65)))))) (q27 (q8 (ieval q12
                                                                                                             (ieval q16 (ieval q20 q65)))) (q17 (ieval q20 q65))) (q21 q65))) = (q8 (ieval q12 (ieval q16 (ieval q20 q65))) (ISigma.fst
                                                                                                             (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q65))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q65)))))) (q27
                                                                                                             (q8 (ieval q12 (ieval q16 (ieval q20 q65)))) (q17 (ieval q20 q65))) (q21 q65)))).ix) := (fun (q65 : NSA.Obj.El q19.obj) =>
                                                                                   let q66 := (q8 (ieval q12 (ieval q16 (ieval q20 q65))) :); have q67 := (@pi_ix _ _ _ (q13 (ieval q16 (ieval q20 q65))) (q17 (ieval q20 q65)) :);
                                                                                   (@pack_apply _ _ _ (q13 (ieval q16 (ieval q20 q65))) (q17 (ieval q20 q65)) (ISigma.fst (itransport (pi q66).ix (ISigma (pack q66)) q67 (q21 q65))) :) :);
                                                                                   have q70 := (Plot.app (legal_ieval q19) (Plot.app (Plot.asLegal q5 q19) q33) :); have q71 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard
                                                                                   (Type 1))) (fixed Type) q19 :); let q72 := (fun i => ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (pack (q8 (ieval q12
                                                                                   (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i))) (q21 i)) :); have q73 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                   (Plot.app (Plot.app q70 q71) q39) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q54) :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => Type) q29 q73 :);
                                                                                   have q75 := (Transfer.Prog.plot_push _ (fun ρ => Type) q74 (@Plot.app q19 _ _ _ _ _ _ _ (@Wire.legal_ix G q19) _ (@Plot.app q19 _ _ q10 _ _ _ _ (Plot.app
                                                                                   (Plot.asLegal q9 q19) q32) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q54))) :); have q76 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ =>
                                                                                   ρ.1.2 = ρ.2) _ _ q69 q75 :); have q81 : (∀ (q77 : NSA.Obj.El q19.obj), Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) × Sigma ρ.2)
                                                                                                                  (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Type)) (fun ρ =>
                                                                                                                  Sigma ρ.2) (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q77)))))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                                                                  ρ.2 → Type) (Arr (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q77))))) (fixed Type)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                                                  Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q77)))))) (pack (q8
                                                                                                                  (ieval q12 (ieval q16 (ieval q20 q77)))))) (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 q77))))).ix (ISigma (pack (q8
                                                                                                                  (ieval q12 (ieval q16 (ieval q20 q77)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 q77)))) (q17 (ieval q20 q77)))
                                                                                                                  (q21 q77))) (ieval (pack (q8 (ieval q12 (ieval q16 (ieval q20 q77))))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16
                                                                                                                  (ieval q20 q77))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 q77)))))) (q27 (q8 (ieval q12 (ieval q16
                                                                                                                  (ieval q20 q77)))) (q17 (ieval q20 q77))) (q21 q77))))) := (fun (q77 : NSA.Obj.El q19.obj) => let q78 := (q8 (ieval q12
                                                                                   (ieval q16 (ieval q20 q77))) :); have q79 := (@pi_ix _ _ _ (q13 (ieval q16 (ieval q20 q77))) (q17 (ieval q20 q77)) :); (@ISigma.snd._proof_1 (q4 (ieval q7
                                                                                   (ieval q12 (ieval q16 (ieval q20 q77))))) (pack q78) (itransport (pi q78).ix (ISigma (pack q78)) q79 (q21 q77)) :) :);
                                                                                   have q82 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ISigma.snd (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma
                                                                                   (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i))) (q21 i))) q76
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q54) :); (@plot_sigma_mk _ _ _ q10 _ (fun i i_1 => NSA.Obj.El (q8 (ieval q12 (ieval q16 (ieval q20 i))) i_1).ix)
                                                                                   (fun i a => instLawElInternalSpaceDyn (q8 (ieval q12 (ieval q16 (ieval q20 i))) a).ix) q72 (fun i => itransport (ieval (pack (q8 (ieval q12 (ieval q16
                                                                                   (ieval q20 i))))) (ISigma.fst (itransport (pi (q8 (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27
                                                                                   (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i))) (q21 i)))) (q8 (ieval q12 (ieval q16 (ieval q20 i))) (ISigma.fst (itransport (pi (q8
                                                                                   (ieval q12 (ieval q16 (ieval q20 i))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17
                                                                                   (ieval q20 i))) (q21 i)))).ix (q90 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17 (ieval q20 i)) (q21 i)) (ISigma.snd (itransport (pi (q8 (ieval q12
                                                                                   (ieval q16 (ieval q20 i))))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 (ieval q20 i)))))) (q27 (q8 (ieval q12 (ieval q16 (ieval q20 i)))) (q17
                                                                                   (ieval q20 i))) (q21 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q54) (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q82) :) :); (@plot_fun q15 (fun i =>
                                                                                   NSA.Obj.El (pi (q8 (ieval q12 (ieval q16 i)))).ix) (fun i x => (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 i))))) × NSA.Obj.El (q8 (ieval q12
                                                                                   (ieval q16 i)) i_1).ix) q10 (Space.prod q10 q10) (fun i => instLawElInternalSpaceDyn (pi (q8 (ieval q12 (ieval q16 i)))).ix) (fun i x => instLawSigmaProd)
                                                                                   (fun i z => let x := itransport (pi (q8 (ieval q12 (ieval q16 i)))).ix (ISigma (pack (q8 (ieval q12 (ieval q16 i))))) (q27 (q8 (ieval q12 (ieval q16 i)))
                                                                                                 (q17 i)) z; ⟨ISigma.fst x, itransport (ieval (pack (q8 (ieval q12 (ieval q16 i)))) (ISigma.fst x)) (q8 (ieval q12 (ieval q16 i))
                                                                                   (ISigma.fst x)).ix (q90 (q8 (ieval q12 (ieval q16 i))) (q17 i) z) (ISigma.snd x)⟩) q97 :) :); (@plot_fun q11 (fun i => Legal (q8 (ieval q12 i))) (fun i x =>
                                                                                   NSA.Obj.El (pi (q8 (ieval q12 i))).ix → (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 i)))) × NSA.Obj.El (q8 (ieval q12 i) i_1).ix) (trivialSpace Unit) q100
                                                                                   (fun i => instLawTrivialSpaceUnit (Legal (q8 (ieval q12 i)))) (fun i x => instLawForallHom) (fun i h z =>
                                                                                   let x := itransport (pi (q8 (ieval q12 i))).ix (ISigma (pack (q8 (ieval q12 i)))) (q27 (q8 (ieval q12 i)) h) z; ⟨ISigma.fst x, itransport (ieval (pack (q8
                                                                                   (ieval q12 i))) (ISigma.fst x)) (q8 (ieval q12 i) (ISigma.fst x)).ix (q90 (q8 (ieval q12 i)) h z) (ISigma.snd x)⟩) q99 :) :); (@plot_fun q6 (fun i =>
                                                                                   Scale.Small G (q4 (ieval q7 i))) (fun i x => Legal (q8 i) → NSA.Obj.El (pi (q8 i)).ix → (i_1 : NSA.Obj.El (q4 (ieval q7 i))) × NSA.Obj.El (q8 i i_1).ix)
                                                                                   (trivialSpace Unit) q103 (fun i => instLawTrivialSpaceUnit (Scale.Small G (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4
                                                                                   (ieval q7 i))] h z => let x := itransport (pi (q8 i)).ix (ISigma (pack (q8 i))) (q27 (q8 i) h) z; ⟨ISigma.fst x, itransport (ieval (pack (q8 i))
                                                                                   (ISigma.fst x)) (q8 i (ISigma.fst x)).ix (q90 (q8 i) h z) (ISigma.snd x)⟩) q102 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (q4 i) → Wire G) (fun i x =>
                                                                                   [Scale.Small G (q4 i)] → Legal x → NSA.Obj.El (pi x).ix → (i : NSA.Obj.El (q4 i)) × NSA.Obj.El (x i).ix) (Space.hom q10 (internalSpace Dyn)) q106 (fun i =>
                                                                                   instLawForallHom) (fun i x => instLawForallHom) (fun i W [Scale.Small G (q4 i)] h z => let x := itransport (pi W).ix (ISigma (pack W)) (q27 W h) z;
                                                                                   ⟨ISigma.fst x, itransport (ieval (pack W) (ISigma.fst x)) (W (ISigma.fst x)).ix (q90 W h z) (ISigma.snd x)⟩) q105 :) :);
                                                                                   (@plot_fun q1 (fun i => Obj) (fun i x => (W : NSA.Obj.El x → Wire G) → [Scale.Small G x] → Legal W → NSA.Obj.El (pi W).ix → (i : NSA.Obj.El x) × NSA.Obj.El
                                                                                      (W i).ix) (internalSpace Dyn) (Space.hom (Space.hom q10 (internalSpace Dyn)) q106) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type))
                                                                                      (fun i x => instLawForallHom) (fun i {I} W [Scale.Small G I] h z => let x := itransport (pi W).ix (ISigma (pack W)) (q27 W h) z; ⟨ISigma.fst x, itransport
                                                                                      (ieval (pack W) (ISigma.fst x)) (W (ISigma.fst x)).ix (q90 W h z) (ISigma.snd x)⟩) q108 :))

theorem tr_tr {A B : NSA.Obj.{0}} (e : A = B) (e' : B = A) (x : A) :
    itransport _ _ e' (itransport _ _ e x) = x := by
  cases e; simp [itransport_eq]

@[simp] theorem slot_splitSlot (h : Legal W) (z : (pi W).ix) :
    slot W h (splitSlot W h z).1 (splitSlot W h z).2 = z := by
  simp [slot,splitSlot,tr_tr]

@[simp] theorem splitSlot_slot (h : Legal W) (i : I) (j : (W i).ix) :
    splitSlot W h (slot W h i j) = ⟨i,j⟩ := by
  let f : ∀ i, pack W i → Σ i, (W i).ix := fun i j => ⟨i,itransport _ _ (pack_apply W h i) j⟩
  let F (x : ISigma (pack W)) := f (ISigma.fst x) (ISigma.snd x)
  change F (itransport _ _ (pi_ix W h) (slot W h i j)) = _
  rw [slot,tr_tr]
  unfold F
  rw [ISigma.apply_mk f]
  simp [f,tr_tr]

theorem slot_cases (h : Legal W) (z : (pi W).ix) : ∃ i j, z = slot W h i j :=
  ⟨_,_,(slot_splitSlot ..).symm⟩

@[simp] theorem slot_inj (h : Legal W) (i : I) (j k : (W i).ix) :
    slot W h i j = slot W h i k ↔ j = k :=
  .intro (fun e => by simpa using congrArg (splitSlot W h) e) (congrArg _)

theorem slot_ne (h : Legal W) {i i' : I} (ne : i ≠ i') (j j') :
    slot W h i j ≠ slot W h i' j' :=
  fun e => ne (by simpa using congrArg (fun z => (splitSlot W h z).1) e)

end
end Little
end OAI.NumberTheory.RankCircuits.HX
