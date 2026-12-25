-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Live
public import OAI.NumberTheory.EllipticRank.Engine.EntailSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

theorem le_gather {I J : NSA.Obj} (h : HFinite I) (F : I ⟶ᵢ HFinset J) (i : I) :
    F i ≤ gather F := by
  rw [gather_splice]; exact le_splice _ (HFinset.mem_univ i)

namespace Market
variable {I : NSA.Obj.{0}} [o.q.Small I]

/-- Coverage of an `o`-small family: use home boards for legal choice,
then valid union. -/
theorem Valid.covers (F : I ⟶ᵢ regions s)
    (p : ∀ i, ∃ D, M.Valid o D ∧ F i ⊆ D.area) :
    ∃ D, M.Valid o D ∧ ∀ i, F i ⊆ D.area := by
  let t := opack fun i => Region.home (F i)
  have v (i) : M.Valid o (t i) ∧ F i ⊆ Board.area (t i) := by
    unfold t
    rw [opack_apply (by exact fun I_1 => @plot_fun.{1, 1, 1, 2} I_1 (fun i => Obj.El.{0} I) (fun i x => Board s) (internalSpace.{1} Dyn.{0}) (internalSpace.{2} Dyn.{1}) (fun i => instLawElInternalSpaceDyn.{0} I) (fun i x =>
                          instLawElInternalSpaceDyn.{1} (HFinset.{1} (owners s))) (fun i i_1 => @Region.home s (@ieval.{0, 1} I (regions s) F i_1)) fun J r x a => @Transfer.Prog.plot_read.{2, 1} J
                          (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Alphabet) fun ρ => Alphabet.Owner ρ.2 → Prop) (fun ρ => Finset.{1} (Alphabet.Owner ρ.1.2)) (fun ρ => @dite.{2} (Finset.{1} (Alphabet.Owner ρ.1.2))
                          (@Set.Finite.{1} (Alphabet.Owner ρ.1.2) (@Set.ofPred.{1} (Alphabet.Owner ρ.1.2) fun j => ρ.2 j)) (Classical.propDecidable (@Set.Finite.{1} (Alphabet.Owner ρ.1.2) (@Set.ofPred.{1} (Alphabet.Owner ρ.1.2) fun j =>
                          ρ.2 j))) (fun h => @Set.Finite.toFinset.{1} (Alphabet.Owner ρ.1.2) (@Set.ofPred.{1} (Alphabet.Owner ρ.1.2) fun j => ρ.2 j) h) fun h => @EmptyCollection.emptyCollection.{1} (Finset.{1} (Alphabet.Owner ρ.1.2))
                          (@Finset.instEmptyCollection.{1} (Alphabet.Owner ρ.1.2))) (fun i => Transfer.Prog.push.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Alphabet) (fun ρ => Alphabet.Owner ρ.2 → Prop) (IPred.{1} (owners s))
                          (Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Alphabet) (fixed.{2} Alphabet) Transfer.Prog.empty s) (@Region.must s (@ieval.{0, 1} I (regions s) F (x i)))) (fun i => HFinset.{1} (owners s)) (fun i =>
                          @Owner.collect._proof_1 s (@Region.must s (@ieval.{0, 1} I (regions s) F (x i)))) (@Transfer.Prog.plot_push.{2, 1} J (@Sigma.{0, 2} PUnit.{1} fun ρ => Alphabet) (fun ρ => Alphabet.Owner ρ.2 → Prop) (fun i =>
      IPred.{1} (owners s)) (fun i => Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Alphabet) (fixed.{2} Alphabet) Transfer.Prog.empty s) (fun i => @Region.must s (@ieval.{0, 1} I (regions s) F (x i)))
      (@legal_auto.{3, 3} (Obj.El.{2} (fixed.{2} (Option.{2} (@Sigma.{0, 2} PUnit.{1} fun ρ => Alphabet)))) (internalSpace.{3} Dyn.{2}) (instLawElInternalSpaceDyn.{2} (fixed.{2} (Option.{2} (@Sigma.{0, 2} PUnit.{1} fun ρ => Alphabet))))
      (instAllLegalEl.{2} (fixed.{2} (Option.{2} (@Sigma.{0, 2} PUnit.{1} fun ρ => Alphabet)))) (Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Alphabet) (fixed.{2} Alphabet) Transfer.Prog.empty s) J) (@Plot.app.{2, 1, 2, 2} J (fun i =>
      Region s) (fun i x => Obj.El.{1} (IPred.{1} (owners s))) (internalSpace.{2} Dyn.{1}) (internalSpace.{2} Dyn.{1}) (fun i => instLawElInternalSpaceDyn.{1} (regions s)) (fun i x => instLawElInternalSpaceDyn.{1} (IPred.{1} (owners s)))
      (fun x => @Region.must s) (@legal_must s J) (fun i => @ieval.{0, 1} I (regions s) F (x i)) (@Plot.app.{1, 1, 1, 2} J (fun i => Obj.El.{0} I) (fun i x => Obj.El.{1} (regions s)) (internalSpace.{1} Dyn.{0}) (internalSpace.{2} Dyn.{1})
      (fun i => instLawElInternalSpaceDyn.{0} I) (fun i x => instLawElInternalSpaceDyn.{1} (regions s)) (fun x => @ieval.{0, 1} I (regions s) F) (@legal_ieval_const.{0, 1} I (regions s) F J) (fun i => x i) ‹@Plot.{1, 1} J (fun i =>
      Obj.El.{0} I)
      (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} I) x›))))]
    obtain ⟨_,d,h⟩ := p i
    exact Region.spec d h
  exact ⟨_,Valid.joinAll t (fun i => (v i).1),
    fun i _ h => Board.area_mono (le_gather (o.q.small_hFinite I) t i) ((v i).2 h)⟩

variable (z : I ⟶ᵢ exprs a)

theorem Live.covers (p : ∀ i, M.Live o (z i)) :
    ∃ D, M.Valid o D ∧ ∀ i, Expr.On (z i) D.area := by
  obtain ⟨D,v,h⟩ := Valid.covers (opack fun i => Expr.footprint (z i)) (by
    intro i
    rw [opack_apply (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Set (Alphabet.Store ρ.1.1.2)) (fun ρ =>
                          {i | ∃ k t, ρ.2 { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) J) (Plot.app (legal_ieval_const z J) ‹Plot x›)))]
    simpa only [Expr.footprint_sub] using (p i).cover)
  refine ⟨D,v,fun i => ?_⟩
  specialize h i
  rw [opack_apply (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Set (Alphabet.Store ρ.1.1.2)) (fun ρ =>
                        {i | ∃ k t, ρ.2 { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) J) (Plot.app (legal_ieval_const z J) ‹Plot x›))),Expr.footprint_sub] at h
  exact h

theorem Live.sum (t) (p : ∀ i, M.Live o (z i)) : M.Live o (Expr.sum t z) := by
  have := o.small I
  obtain ⟨_,v,h⟩ := Live.covers z p
  exact ⟨B.good_sum _ _ (fun i => (p i).good),_,v,Expr.on_sum _ _ (fun i _ => h i)⟩

theorem Silent.sum (t) (live : ∀ i, M.Live o (z i)) (hr : B.sense r) (md : G.Mod d)
    (p : ∀ i, M.Silent o {see r d (z i)}) : M.Silent o {see r d (Expr.sum t z)} :=
  let ⟨_,v,h⟩ := Live.covers z live
  ⟨_,v,.sum z v.ok hr md t (fun i => (p i).knows v (by simp [h]))⟩

theorem Silent.joinAll (F : I ⟶ᵢ HFinset (claims s))
    (live : ∀ i, ∃ D, M.Valid o D ∧ Guard.On (F i) D.area)
    (p : ∀ i, M.Silent o (F i)) : M.Silent o (gather F) := by
  obtain ⟨D,v,h⟩ := Valid.covers (opack fun i => Guard.footprint (F i)) (by
    intro i
    rw [opack_apply (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ =>
                          {i | ∃ c ∈ ρ.2, ∃ k t, c.expr { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app (legal_ieval_const F J) ‹Plot x›)))]
    simpa only [Guard.footprint_sub] using live i)
  refine ⟨D,v,.joinAll v.ok F (fun i => (p i).knows v ?_)⟩
  specialize h i
  rw [opack_apply (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Finset (Alphabet.Claim ρ.2)) (fun ρ => Set (Alphabet.Store ρ.1.2)) (fun ρ =>
                        {i | ∃ c ∈ ρ.2, ∃ k t, c.expr { tag := k, time := t, store := i } ≠ 0}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Finset (Alphabet.Claim ρ.2)) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app (legal_ieval_const F J) ‹Plot x›))),Guard.footprint_sub] at h
  exact h
