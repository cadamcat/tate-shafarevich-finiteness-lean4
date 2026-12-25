-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Stack
public import OAI.NumberTheory.EllipticRank.HX.SectorOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Obj.Sector
variable {X Y M : C.Obj} (t : X.Sector)

/-- Cut membership under the span. -/
theorem mem_span (x : t.hi.obj.El s) (U : t.obj.Sub) :
    t.hi.inc x ∈ₕ t.up U ↔ t.proj x ∈ₕ U := by
  induction x using El.ind
  rename_i p hp
  have e : t.proj (t.hi.obj.view p hp) = t.obj.view p hp := t.ksub.proj_view _ _
  simp [e]

theorem span (U : t.obj.Sub) :
    t.hi.inc.image (t.proj.preimage U) = t.up U := by
  ext y
  rw [Hom.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (t.mem_span ..).mpr (Hom.mem_preimage.mp hx)
  intro hy
  obtain ⟨x,rfl⟩ := Sub.exists_inc
    (Sub.leAt_iff.mp (LeAt.of_le (t.le_hi U)) hy)
  exact ⟨x,Hom.mem_preimage.mpr ((t.mem_span ..).mp hy),rfl⟩

/-- Two presentations of the same subquotient agree (iso, respecting how cuts lift). -/
theorem align {f : M ⟶ₕ X} {q : M ⟶ₕ Y}
    (i : f.Injective) (r : q.Surjective) (lo : f.image q.ker = t.lo) (hi : f.range = t.hi) :
    ∃ e : Y ≃ₕ t.obj, ∀ U : Y.Sub, t.up (e.hom.image U) = f.image (q.preimage U) := by
  let F := f.corestrict t.hi hi.le
  let Q := t.proj.comp F
  have a {s} (x : M.El s) (U) : f x ∈ₕ t.up U ↔ Q x ∈ₕ U := by
    simpa only [Q,Hom.comp_apply,F,Hom.inc_corestrict] using t.mem_span (F x) U
  have k {s} (x : M.El s) : q x = 0 ↔ Q x = 0 := by
    rw [← Hom.mem_ker,← i.apply_mem_image,lo,← t.up_bot,a,Sub.mem_bot]
  let g := q.epiDesc Q r (by
    rw [← leAt_top,Sub.leAt_iff]
    exact fun x hx => Hom.mem_ker.mpr ((k x).mp (Hom.mem_ker.mp hx)))
  have e {s} (x : M.El s) : g (q x) = Q x := Hom.epiDesc_spec ..
  have j : g.Injective := by
    rw [Hom.injective_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := r y
    rw [e] at hy
    exact (k _).mpr hy
  have w (U) : t.up (g.image U) = f.image (q.preimage U) := by
    have b (x : M.El ⊤) : f x ∈ₕ t.up (g.image U) ↔ x ∈ₕ q.preimage U := by
      rw [a, ← e, j.apply_mem_image,Hom.mem_preimage]
    ext y
    rw [Hom.mem_image]
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := Hom.mem_range.mp
        (Sub.leAt_iff.mp (LeAt.of_le ((t.le_hi _).trans hi.ge)) hy)
      exact ⟨x,(b x).mp hy,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (b x).mpr hx
  refine ⟨⟨g,j,?_⟩,w⟩
  rw [← Hom.range_eq_top_iff, Hom.range,← up_inj,w,Hom.preimage_top,up_top]
  exact hi

variable {A : I → C.Obj} [G.Small I]

/-- Stacking sectors in a larger room: the product of subquotients agrees
  with the induced subquotient, compatibly with lifting product cuts. -/
theorem pavilion (a : ∀ i, (A i).Sector) {f : (Πₕ i, A i) ⟶ₕ Y} (i : f.Injective)
    (hA : Legal A) (ha : Legal a) :
    let t := (pi a hA ha).image f
    ∃ e : (Πₕ i, (a i).obj) ≃ₕ t.obj,
      ∀ U : ∀ i, (a i).obj.Sub, Legal U →
        t.up (e.hom.image (.pi U)) = f.image (.pi (fun i => (a i).up (U i))) := by
  intro t
  let m := Hom.block (fun i => (a i).hi.inc)
  let q := Hom.block (fun i => (a i).proj)
  have j : (f.comp m).Injective := by
    apply i.comp
    unfold m; rw [← Hom.ker_eq_bot_iff,Hom.ker_block (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1)) (Plot.app
      (ha J) a_1))) (hB := by exact fun I => hA I) (hg := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_inc J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1)) (Plot.app
      (ha J) a_1)))]
    exact of_eq_true
            (Eq.trans
              (congrFun'
                (congrArg Eq
                  (Eq.trans
                    (congrArg Sub.pi
                      (funext fun i =>
                        (fun i => (fun i => Hom.Injective.ker (Sub.inc_injective (a i).hi)) i) i))
                    Sub.pi_bot))
                ⊥)
              (eq_self ⊥))
  have r : q.Surjective := by
    unfold q; rw [← Hom.range_eq_top_iff,Hom.range_block (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1)) (Plot.app
      (ha J) a_1))) (hB := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))
      (hg := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_proj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))]
    exact of_eq_true
            (Eq.trans
              (congrFun'
                (congrArg Eq
                  (Eq.trans
                    (congrArg Sub.pi
                      (funext fun i =>
                        (fun i => (fun i => Hom.Surjective.range (proj_surjective (a i))) i) i))
                    (Sub.pi_top
                      (id fun I_1 =>
                        plot_fun fun J r x a_1 =>
                          Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1)))))
                ⊤)
              (eq_self ⊤))
  have p (U : ∀ i, (a i).obj.Sub) (l : Legal U) :
      (f.comp m).image (q.preimage (.pi U)) = f.image (.pi (fun i => (a i).up (U i))) := by
    unfold m q; rw [Hom.image_comp,Hom.preimage_block_pi (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1)) (Plot.app
      (ha J) a_1))) (hB := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))
      (hg := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_proj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1)) (hV := by exact fun I => l I),Hom.image_block_pi
      (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))) (hB := by exact fun I => hA I)
      (hg := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_inc J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1)))
      (hU := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (Plot.app (Plot.app (Sub.legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a_1))
                  (Plot.app (ha J) a_1)))) (Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))) (Plot.app (Plot.app (legal_proj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))) (Plot.app (l J) a_1))]
    simp only [span]
  have lo : (f.comp m).image q.ker = t.lo := by
    simpa only [Sub.pi_bot] using! p (fun _ => ⊥) (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Sub.legal_bot J) (Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1)))
  have hi : (f.comp m).range = t.hi := by
    exact Eq.mp
            (congrFun'
              (congrArg Eq
                (congrArg (Hom.image (Hom.comp f m))
                  (Eq.trans
                    (congrArg (Hom.preimage q)
                      (Sub.pi_top
                        (id fun I_1 =>
                          plot_fun fun J r x a_1 =>
                            Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1))))
                    (Hom.preimage_top q))))
              (Hom.image f (Sub.pi fun i => up (a i) ⊤)))
            (p (fun x => ⊤) fun I_1 =>
              plot_fun fun J r x a_1 =>
                Plot.app (Sub.legal_top J)
                  (Plot.app (Plot.app (legal_obj J) (Plot.app (hA J) a_1)) (Plot.app (ha J) a_1)))
  obtain ⟨e,s⟩ := t.align j r lo hi
  exact ⟨e,fun U l => (s _).trans (p U l)⟩
