-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Rich
public import OAI.NumberTheory.RankCircuits.Rich.Space

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA


universe u v w

variable {I : Obj}

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}

theorem Petit.knotted (h : Petit x) : Knotted x := h.small

theorem Petit.of_knotted (s : Knotted x) (h : Legal x) : Petit x :=
  ⟨h,s⟩

end

/-- A petit family of internal data is boxed, given ALSO a kernel
condition on the family of objects. -/
theorem Petit.boxed {D : I → Obj} {x : ∀ i, D i} (h : Petit x) (hd : Knotted D) :
    Boxed x := by
  have : Petit (fun i => ibox (x i)) := by (set_option backward.isDefEq.respectTransparency false in
                                            have q11 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : D q1 ≍ D q2) (q4 : x q1 ≍ x q2) => have q9 := (fun (q5 : Obj.El (D q1)) (q6 : Obj.El (D q1)) (q7 : q5 ≍ q6) => @Eq.ndrec (Obj.El (D q1)) q5
                                              (fun x' => ibox q5 ≍ ibox x') (@HEq.refl (Obj.El Dyn) (ibox q5)) q6 (eq_of_heq q7) :);
                                              (@Eq.ndrec Obj (D q1) (fun A' => ∀ (x : Obj.El (D q1)) (x' : Obj.El A'), x ≍ x' → ibox x ≍ ibox x') q9 (D q2) (eq_of_heq q3) (x q1) (x q2) q4 :)
                                            have q12 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q11) hd) (knotted h)
                                            have q20 := fun (q13 : Probe) => have q18 := (fun (q14 : Probe) (q15 : Obj.El (Arr q14.obj q13.obj)) (q16 : Obj.El q14.obj → Obj.El I) (q17 : Plot q16) => plot_ibox (Plot.app
                                              (legal h q14) q17) :); (@plot_fun q13 (fun i => Obj.El I) (fun i x => Obj.El Dyn) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                        instLawElInternalSpaceDyn Dyn) (fun i i_1 => ibox (x i_1)) q18 :)
                                            exact of_knotted q12 q20)
  exact this.internal

private theorem small_test {P : Probe} (B : P → Obj) (hb : IsInternal B)
    [∀ p, Testable (B p)] (r : I ⟶ᵢ P)
    (x : ∀ i, B (r i)) (h : Boxed x) : Knotted x := by
  have := hb.testable_extend
  apply (OnKernel.test (hb.pair_internal (isInternal_arr r) h)).mp
  intro i j e
  have he : (⟨r i, x i⟩ : Σ p, B p) = ⟨r j, x j⟩ := by
    rw [← hb.slot_pair (r i) (x i), ← hb.slot_pair (r j) (x j), e]
  exact (Sigma.mk.inj he).2

theorem Boxed.knotted {D : I → Obj} [∀ i, Testable (D i)]
    {x : ∀ i, D i} (h : Boxed x) (hd : Knotted D) : Knotted x := by
  obtain ⟨_,u,r,e⟩ := OnKernel.factor hd
  have t := h.family.comp (isInternal_arr u)
  have H : D = fun i => D (u (r i)) := funext fun i => (eq_of_heq (e i)).symm
  revert x
  rw [H]
  intro x hx
  exact small_test _ t r x hx

/-- Boxed implies petit when the object family is constant along a
small projection's kernel and the objects are testable. -/
theorem Boxed.petit {D : I → Obj} [∀ i, Testable (D i)]
    {x : ∀ i, D i} (h : Boxed x) (hd : Knotted D) : Petit x :=
  ⟨h.legal,h.knotted hd⟩


theorem IsInternal.id : IsInternal (fun i : I => i) := by (set_option backward.isDefEq.respectTransparency false in
                                                           have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
                                                             (GermKit.U.standard (Type u_1)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                             (Type u_1)) _ I _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q22 := (fun (q7 : Obj.El (Arr I I)) (q8 : Reidx q1)
                                                             (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → q2 (q8.run i)) (q10 : Rep q8.stage q7 q9) => have q20 := (fun (q11 : Obj.El I) (q12 : Reidx q8.stage)
                                                             (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
                                                             (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.models_push _
                                                             (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q8.run (q12.run i))) q15 (Rep.reidx (Rep.reidx q3 q8) q12) :); have q17 := (Transfer.Prog.models_push _
                                                             (fun ρ => ρ.1.2 → ρ.2) (Arr I I) _ q7 _ (fun i => q9 (q12.run i)) q16 (Rep.reidx q10 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q17 q14 :);
                                                             have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I I q7 q11) _ q18 :); (Transfer.tr_eq _ _ _ (ieval q7 q11) _ _ q14 q19 :) :); (Transfer.tr_all _ _ (fun i =>
                                                             i = ieval q7 i) (fun i i_1 => i_1 = q9 i i_1) (Rep.reidx q3 q8) q20 :) :); have q23 := (@Transfer.tr_ex q1 (Arr I I) (fun i => q2 i → q2 i) (fun g =>
                                                             ∀ (i : Obj.El I), i = ieval g i) (fun i g => ∀ (i_1 : q2 i), i_1 = g i_1) q6 q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => @AutoInt.solve (q2 q24) (q2 q24) (fun i =>
                                                             i) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q27 :)
                                                           exact AutoInt.of_spec (Transfer.doneClose _ _ q29))

theorem IsPredicate.pull {J : Obj} {p : I → Prop} (h : IsPredicate p)
    {f : J → I} (hf : IsInternal f) :
    IsPredicate (fun j => p (f j)) :=
  (predicate_iff _).mpr (((predicate_iff _).mp h).comp hf)

theorem IsPredicate.petit {p : I → Prop} (h : IsPredicate p) : Petit p := by
  refine ⟨h.legal,?_⟩
  obtain ⟨q,h⟩ := h
  apply OnKernel.split q
  · apply OnKernel.all
    intro i j
    rw [h, h, eq_true (ival_mem i), eq_true (ival_mem j)]
  · apply OnKernel.all
    intro i j
    rw [h, h, eq_false (mem_other.mp (ival_mem i)), eq_false (mem_other.mp (ival_mem j))]

theorem Petit.predicate {p : I → Prop} (h : Petit p) : IsPredicate p := by
  obtain ⟨_,r,q,l,rfl⟩ := h.factor
  exact l.predicate.pull (isInternal_arr r)

theorem Boxed.isInternal_ibox {D : I → Obj} {x : ∀ i, D i}
    (h : Boxed x) : IsInternal (fun i => ibox (x i)) := h
