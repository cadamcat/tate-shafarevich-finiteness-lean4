-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Torsion
public import OAI.NumberTheory.EllipticRank.Down.Pencil

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

lemma rank_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) :
    (f.pair g).rank = f.rank + (g.image f.ker).dim := by
  have h := (f.pair g).dim_ker_add_range
  rw [show (f.pair g).ker = f.ker ⊓ g.ker by ext; simp] at h
  unfold Hom.rank
  linarith only [h, f.dim_ker_add_range, g.dim_inf_ker_add_image f.ker]

lemma range_copair (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) :
    (f.copair g).range = f.range ⊔ g.range := by
  ext
  simp only [Sub.mem_sup,Hom.mem_range]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩, by rw [Hom.copair_apply]⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨x.pair y, by simp⟩

lemma rank_block (f : I → (X ⟶ₕ Y)) (lf : Legal f) :
    (Hom.block f).rank = Scale.sum (fun i => (f i).rank) := by
  unfold Hom.rank
  rw [Hom.range_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hg := by exact fun I => lf I), Sub.dim_pi
    (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_range J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lf J) a)) (fun i =>
    (f i).range)]

lemma rank_pow (f : X ⟶ₕ Y) (I : NSA.Obj.{0}) [G.Small I] :
    (f.pow I).rank = G.res (hcard I) * f.rank := by
  rw [Hom.pow,rank_block (lf := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) (fun _ : I => f),Scale.sum_const]

lemma rank_kernel {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} (h : f.ker ≤ g.ker) : g.rank ≤ f.rank := by
  unfold Hom.rank
  linarith only [Sub.dim_mono h,g.dim_ker_add_range,f.dim_ker_add_range]

/-- Augment sample diagonal by a row of `v`. -/
def rows (p : I → (X ⟶ₕ Y)) (v : X ⟶ₕ Y) :
    X.pow I ⟶ₕ Y.pow I ×ₕ Y :=
  (Hom.block p).pair (Hom.copi (fun _ => v))

/-- Augment sample diagonal by a column of `v`. -/
def cols (p : J → (X ⟶ₕ Y)) (v : X ⟶ₕ Y) :
    (X.pow J ×ₕ X) ⟶ₕ Y.pow J :=
  (Hom.block p).copair (Hom.pi (fun _ => v))

/-- Rank gains from row and column augmentation together cost only one `v`-rank. -/
lemma split_capacity
    (p : I → (X ⟶ₕ Y)) (q : J → (X ⟶ₕ Y)) (v : X ⟶ₕ Y)
    (compat : ∀ i j, v.image (p i).ker ≤ (q j).range)
    (lp : Legal p) (lq : Legal q) :
    (rows p v).rank + (cols q v).rank ≤
      Scale.sum (fun i => (p i).rank) + Scale.sum (fun j => (q j).rank) + v.rank := by
  let W := (Hom.copi (fun _ : I => v)).image (Hom.block p).ker
  rw [rows,rank_pair,←rank_block (lf := by exact fun I => lp I) p,←rank_block (lf := by exact fun I => lq I) q,cols]
  let copy := Hom.pi (fun _ : J => Hom.id Y)

  have sub {Z : Y.Sub} (hz : ∀ i, v.image (p i).ker ≤ Z) : W ≤ Z := by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    rw [Hom.ker_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hg := by exact fun I => lp I), Sub.mem_pi
      (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_ker J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lp J) a))] at hx
    rw [Hom.copi_apply (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hf := by exact fun I_1 => plot_fun fun J r x a => legal_auto v J)]
    exact Z.sum_mem (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (legal_auto X J)) (legal_auto Y J)) (legal_auto v J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => legal_auto X J_1)) (legal_auto x J)) a)) fun i => hz i (Hom.mem_image.mpr ⟨_,hx i,rfl⟩)
  have h₁ : W ≤ v.range := sub fun i => v.image_mono le_top
  have h₂ : copy.image W ≤ (Hom.block q).range := by
    rw [Hom.range_block (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto X J_1) (hB := by exact fun I => plot_fun fun J_1 r x a => legal_auto Y J_1) (hg := by exact fun I => lq I),Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J_1 r x a => legal_auto Y J_1) (hU := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Hom.legal_range J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (Plot.app
      (lq J_1) a))]
    intro j
    exact Eq.mpr
            (id
              (congrArg (Sub.contains (Hom.range (q j)))
                (Eq.trans
                  (Hom.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1)
                    (id fun I => plot_fun fun J_1 r x a => legal_auto (Hom.id Y) J_1))
                  (Hom.id_apply x))))
            (sub (fun i => compat i j) hx)
  have h₃ : W.dim + (copy.image v.range).dim ≤ (copy.image W).dim + v.range.dim := by
    linarith only [copy.dim_inf_ker_add_image W,copy.dim_inf_ker_add_image v.range,
      Sub.dim_mono (inf_le_inf_right copy.ker h₁)]
  change _ + W.dim + _ ≤ _
  unfold Hom.rank
  rw [range_copair,
    show Hom.pi (fun _ : J => v) = copy.comp v by ext; (rename_i p4_1 p4_2 p4_3 p4_4; exact of_eq_true (Eq.trans (congr (congrArg Eq (Hom.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1) (id fun I => plot_fun
                                                    fun J_1 r x a => legal_auto v J_1))) (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (Hom.comp_apply (Hom.pi fun x => Hom.id Y) v p4_3)) p4_4) (Hom.eval_pi (id fun I => plot_fun
                                                    fun J_1 r x a => legal_auto Y J_1) (id fun I => plot_fun fun J_1 r x a => legal_auto (Hom.id Y) J_1))) (Hom.id_apply (Hom.apply v p4_3)))) (eq_self (Hom.apply v p4_3)))),
    show (copy.comp v).range = copy.image v.range from Hom.image_comp ..]
  linarith only [h₃,(Hom.block q).range.dim_inf_add_sup (copy.image v.range),
    Sub.dim_mono (le_inf h₂ (copy.image_mono h₁))]

lemma row_affine (p q : I → (X ⟶ₕ Y)) (u v : X ⟶ₕ Y) (a : G.Integer)
    (lp : Legal p) (lq : Legal q) :
    rows (fun i => p i + a • q i) (u + a • v) = rows p u + a • rows q v := by
  refine Hom.pi_left_ext (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) ?_
  intro i
  ext x : 1
  apply El.ext
  · exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (congrArg El.fst (Eq.trans (Hom.comp_apply (Hom.pair (Hom.block fun i => p i + a • q i) (Hom.copi fun x => u + a • v)) (Hom.single (fun i => X) i) x) (Eq.trans (Hom.pair_apply
    (Hom.block fun i => p i + a • q i) (Hom.copi fun x => u + a • v) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg El.pair (Eq.trans (Hom.block_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 =>
    plot_fun fun J r x a => legal_auto Y J) (id fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lp J) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_hsmul J) (legal_auto X J)) (legal_auto Y J)) (legal_auto a J)) (Plot.app (lq J) a_1)))) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.single (fun i => Y) i)) (Eq.trans (Hom.add_apply (p i) (a • q i) x) (congrArg (HAdd.hAdd
    (Hom.apply (p i) x)) (smul_apply a (q i) x)))) (Hom.apply_add (Hom.single (fun i => Y) i) (Hom.apply (p i) x) (a • Hom.apply (q i) x))) (congrArg (HAdd.hAdd (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x))) (map_smul a
    (Hom.single (fun i => Y) i) (Hom.apply (q i) x)))))) (Eq.trans (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a_1 => legal_auto (u + a • v) J)) (Eq.trans (Hom.add_apply u
    (a • v) x) (congrArg (HAdd.hAdd (Hom.apply u x)) (smul_apply a v x)))))))) (El.fst_pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x) + a • Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x))
    (Hom.apply u x + a • Hom.apply v x)))) (Eq.trans (Eq.trans (congrArg El.fst (Eq.trans (Hom.comp_apply (Hom.pair (Hom.block p) (Hom.copi fun x => u) + a • Hom.pair (Hom.block q) (Hom.copi fun x => v)) (Hom.single (fun i => X) i) x)
    (Eq.trans (Hom.add_apply (Hom.pair (Hom.block p) (Hom.copi fun x => u)) (a • Hom.pair (Hom.block q) (Hom.copi fun x => v)) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg HAdd.hAdd (Eq.trans (Hom.pair_apply (Hom.block p)
    (Hom.copi fun x => u) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg El.pair (Hom.block_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto Y J) (id fun I =>
    lp I))) (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto u J))))) (Eq.trans (smul_apply a (Hom.pair (Hom.block q) (Hom.copi fun x => v)) (Hom.apply (Hom.single
    (fun i => X) i) x)) (congrArg (HSMul.hSMul a) (Eq.trans (Hom.pair_apply (Hom.block q) (Hom.copi fun x => v) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg El.pair (Hom.block_single (id fun I_1 => plot_fun fun J r x a =>
    legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto Y J) (id fun I => lq I))) (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto v J))))))))))
    (El.fst_add (El.pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x)) (Hom.apply u x)) (a • El.pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x)) (Hom.apply v x)))) (congr (congrArg HAdd.hAdd (El.fst_pair
    (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x)) (Hom.apply u x))) (Eq.trans (fst_smul a (El.pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x)) (Hom.apply v x))) (congrArg (HSMul.hSMul a) (El.fst_pair (Hom.apply
    (Hom.single (fun i => Y) i) (Hom.apply (q i) x)) (Hom.apply v x))))))) (eq_self (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x) + a • Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x))))
  · exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (congrArg El.snd (Eq.trans (Hom.comp_apply (Hom.pair (Hom.block fun i => p i + a • q i) (Hom.copi fun x => u + a • v)) (Hom.single (fun i => X) i) x) (Eq.trans (Hom.pair_apply
    (Hom.block fun i => p i + a • q i) (Hom.copi fun x => u + a • v) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg El.pair (Eq.trans (Hom.block_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 =>
    plot_fun fun J r x a => legal_auto Y J) (id fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lp J) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_hsmul J) (legal_auto X J)) (legal_auto Y J)) (legal_auto a J)) (Plot.app (lq J) a_1)))) (Eq.trans (Eq.trans (congrArg (Hom.apply (Hom.single (fun i => Y) i)) (Eq.trans (Hom.add_apply (p i) (a • q i) x) (congrArg (HAdd.hAdd
    (Hom.apply (p i) x)) (smul_apply a (q i) x)))) (Hom.apply_add (Hom.single (fun i => Y) i) (Hom.apply (p i) x) (a • Hom.apply (q i) x))) (congrArg (HAdd.hAdd (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x))) (map_smul a
    (Hom.single (fun i => Y) i) (Hom.apply (q i) x)))))) (Eq.trans (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a_1 => legal_auto (u + a • v) J)) (Eq.trans (Hom.add_apply u
    (a • v) x) (congrArg (HAdd.hAdd (Hom.apply u x)) (smul_apply a v x)))))))) (El.snd_pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x) + a • Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x))
    (Hom.apply u x + a • Hom.apply v x)))) (Eq.trans (Eq.trans (congrArg El.snd (Eq.trans (Hom.comp_apply (Hom.pair (Hom.block p) (Hom.copi fun x => u) + a • Hom.pair (Hom.block q) (Hom.copi fun x => v)) (Hom.single (fun i => X) i) x)
    (Eq.trans (Hom.add_apply (Hom.pair (Hom.block p) (Hom.copi fun x => u)) (a • Hom.pair (Hom.block q) (Hom.copi fun x => v)) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg HAdd.hAdd (Eq.trans (Hom.pair_apply (Hom.block p)
    (Hom.copi fun x => u) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg El.pair (Hom.block_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto Y J) (id fun I =>
    lp I))) (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto u J))))) (Eq.trans (smul_apply a (Hom.pair (Hom.block q) (Hom.copi fun x => v)) (Hom.apply (Hom.single
    (fun i => X) i) x)) (congrArg (HSMul.hSMul a) (Eq.trans (Hom.pair_apply (Hom.block q) (Hom.copi fun x => v) (Hom.apply (Hom.single (fun i => X) i) x)) (congr (congrArg El.pair (Hom.block_single (id fun I_1 => plot_fun fun J r x a =>
    legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto Y J) (id fun I => lq I))) (Hom.copi_single (id fun I_1 => plot_fun fun J r x a => legal_auto X J) (id fun I_1 => plot_fun fun J r x a => legal_auto v J))))))))))
    (El.snd_add (El.pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x)) (Hom.apply u x)) (a • El.pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x)) (Hom.apply v x)))) (congr (congrArg HAdd.hAdd (El.snd_pair
    (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (p i) x)) (Hom.apply u x))) (Eq.trans (snd_smul a (El.pair (Hom.apply (Hom.single (fun i => Y) i) (Hom.apply (q i) x)) (Hom.apply v x))) (congrArg (HSMul.hSMul a) (El.snd_pair (Hom.apply
    (Hom.single (fun i => Y) i) (Hom.apply (q i) x)) (Hom.apply v x))))))) (eq_self (Hom.apply u x + a • Hom.apply v x)))

lemma col_affine (p q : J → (X ⟶ₕ Y)) (u v : X ⟶ₕ Y) (a : G.Integer)
    (lp : Legal p) (lq : Legal q) :
    cols (fun i => p i + a • q i) (u + a • v) = cols p u + a • cols q v := by
  ext x j
  refine Eq.mpr
           (id
             (congr
               (congrArg Eq
                 (Eq.trans
                   (Eq.trans
                     (congrFun'
                       (congrArg El.eval
                         (Hom.copair_apply (Hom.block fun i => p i + a • q i) (Hom.pi fun x => u + a • v) x))
                       j)
                     (El.eval_add (Hom.apply (Hom.block fun i => p i + a • q i) (El.fst x))
                       (Hom.apply (Hom.pi fun x => u + a • v) (El.snd x)) j))
                   (congr
                     (congrArg HAdd.hAdd
                       (Eq.trans
                         (Hom.eval_block (id fun I => plot_fun fun J_1 r x a => legal_auto X J_1)
                           (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1)
                           (id fun I =>
                             plot_fun fun J_1 r x a_1 =>
                               Plot.app
                                 (Plot.app
                                   (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto X J_1))
                                     (legal_auto Y J_1))
                                   (Plot.app (lp J_1) a_1))
                                 (Plot.app
                                   (Plot.app
                                     (Plot.app (Plot.app (legal_hsmul J_1) (legal_auto X J_1))
                                       (legal_auto Y J_1))
                                     (legal_auto a J_1))
                                   (Plot.app (lq J_1) a_1))))
                         (Eq.trans (Hom.add_apply (p j) (a • q j) (El.eval (El.fst x) j))
                           (congrArg (HAdd.hAdd (Hom.apply (p j) (El.eval (El.fst x) j)))
                             (smul_apply a (q j) (El.eval (El.fst x) j))))))
                     (Eq.trans
                       (Hom.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1)
                         (id fun I => plot_fun fun J_1 r x a_1 => legal_auto (u + a • v) J_1))
                       (Eq.trans (Hom.add_apply u (a • v) (El.snd x))
                         (congrArg (HAdd.hAdd (Hom.apply u (El.snd x))) (smul_apply a v (El.snd x))))))))
               (Eq.trans
                 (Eq.trans
                   (congrFun'
                     (congrArg El.eval
                       (Eq.trans
                         (Hom.add_apply (Hom.copair (Hom.block p) (Hom.pi fun x => u))
                           (a • Hom.copair (Hom.block q) (Hom.pi fun x => v)) x)
                         (congr (congrArg HAdd.hAdd (Hom.copair_apply (Hom.block p) (Hom.pi fun x => u) x))
                           (Eq.trans (smul_apply a (Hom.copair (Hom.block q) (Hom.pi fun x => v)) x)
                             (Eq.trans
                               (congrArg (HSMul.hSMul a)
                                 (Hom.copair_apply (Hom.block q) (Hom.pi fun x => v) x))
                               (smul_add a (Hom.apply (Hom.block q) (El.fst x))
                                 (Hom.apply (Hom.pi fun x => v) (El.snd x))))))))
                     j)
                   (El.eval_add
                     (Hom.apply (Hom.block p) (El.fst x) + Hom.apply (Hom.pi fun x => u) (El.snd x))
                     (a • Hom.apply (Hom.block q) (El.fst x) + a • Hom.apply (Hom.pi fun x => v) (El.snd x))
                     j))
                 (congr
                   (congrArg HAdd.hAdd
                     (Eq.trans
                       (El.eval_add (Hom.apply (Hom.block p) (El.fst x))
                         (Hom.apply (Hom.pi fun x => u) (El.snd x)) j)
                       (congr
                         (congrArg HAdd.hAdd
                           (Hom.eval_block (id fun I => plot_fun fun J_1 r x a => legal_auto X J_1)
                             (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1) (id fun I => lp I)))
                         (Hom.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1)
                           (id fun I => plot_fun fun J_1 r x a => legal_auto u J_1)))))
                   (Eq.trans
                     (El.eval_add (a • Hom.apply (Hom.block q) (El.fst x))
                       (a • Hom.apply (Hom.pi fun x => v) (El.snd x)) j)
                     (congr
                       (congrArg HAdd.hAdd
                         (Eq.trans (eval_smul a (Hom.apply (Hom.block q) (El.fst x)) j)
                           (congrArg (HSMul.hSMul a)
                             (Hom.eval_block (id fun I => plot_fun fun J_1 r x a => legal_auto X J_1)
                               (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1)
                               (id fun I => lq I)))))
                       (Eq.trans (eval_smul a (Hom.apply (Hom.pi fun x => v) (El.snd x)) j)
                         (congrArg (HSMul.hSMul a)
                           (Hom.eval_pi (id fun I => plot_fun fun J_1 r x a => legal_auto Y J_1)
                             (id fun I => plot_fun fun J_1 r x a => legal_auto v J_1))))))))))
           (?_ :
             Hom.apply (p j) (El.eval (El.fst x) j) + a • Hom.apply (q j) (El.eval (El.fst x) j) +
                 (Hom.apply u (El.snd x) + a • Hom.apply v (El.snd x)) =
               Hom.apply (p j) (El.eval (El.fst x) j) + Hom.apply u (El.snd x) +
                 (a • Hom.apply (q j) (El.eval (El.fst x) j) + a • Hom.apply v (El.snd x)))
  abel

/-- Pencil inequality. -/
lemma rank_affine [Flat Y] [Nonempty I] (A B : X ⟶ₕ Y) (t : I → G.Integer)
    (p : I → (X ⟶ₕ Y)) (hp : ∀ i, p i = A + t i • B) (ht : Function.Injective t)
    (lp : Legal p) :
    (G.res (hcard I)-1) * A.rank ≤ Scale.sum (fun i => (p i).rank) ∧
    (G.res (hcard I)-1) * B.rank ≤ Scale.sum (fun i => (p i).rank) := by
  let T i := Hom.scalar Y (t i)
  have h₀ : ∀ i W, (T i).image W ≤ W := fun i W =>
    Hom.image_le_iff.mpr fun _ => smul_mem _

  have h₁ : ∀ i j, i ≠ j → (T i - T j).Injective := by
    intro i j h
    unfold T
    rw [← Hom.scalar_sub]
    exact Flat.inj (sub_ne_zero.mpr (ht.ne h))
  have he : ∀ i, p i = A + (T i).comp B := hp
  constructor
  · have h := Pencil.eval (lp := by exact fun I => lp I) ⊤ ⊥ A B T h₀ h₁ p he 0 0 (by
      intro s _ W
      refine le_of_eq (Sub.leak_eq_zero.mpr ?_)
      rw [Hom.image_le_iff]; intro; simp)
    simpa [Hom.rank,show Hom.comp (0 : Y ⟶ₕ Y) B = 0 by ext; simp] using h
  · have h := Pencil.leading (lp := by exact fun I => lp I) ⊤ ⊥ B p (Pencil.diff_affine _ _ _ _ _ _ he h₀ h₁)
    simpa [Hom.rank] using h

/-- Split capacity for a pencil: if ranks of sample values and leading coefficient are
bounded, bound on sum of augmented ranks. -/
lemma split_affine [Flat Y] (u v : X ⟶ₕ Y) (r : I → G.Integer) (c : J → G.Integer)
    (disj : ∀ i j, r i ≠ c j) (z : G.R)
    (a : ∀ i, (u + r i • v).rank ≤ z)
    (b : ∀ j, (u + c j • v).rank ≤ z) (d : v.rank ≤ z)
    (lr : Legal r) (lc : Legal c) :
    (rows (fun i => u + r i • v) v).rank + (cols (fun j => u + c j • v) v).rank ≤
      (G.res (hcard I) + G.res (hcard J) + 1) * z := by
  refine (split_capacity (lp := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J)) (legal_auto Y J)) (legal_auto u J)) (Plot.app (Plot.app (Plot.app (Plot.app
    (legal_hsmul J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lr J) a)) (legal_auto v J)))
    (lq := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (legal_auto u J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J_1)
    (legal_auto X J_1)) (legal_auto Y J_1)) (Plot.app (lc J_1) a)) (legal_auto v J_1))) _ _ v ?_).trans ?_
  · intro i j
    rw [Hom.image_le_iff]
    intro x hx
    apply Flat.unsmul_mem (sub_ne_zero.mpr (disj i j).symm)
    refine Hom.mem_range.mpr ⟨x,?_⟩
    have h := Hom.mem_ker.mp hx
    simp [sub_smul] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h]
    abel
  · rw [add_mul,add_mul,one_mul,← Scale.sum_const,← Scale.sum_const]
    exact add_le_add (add_le_add
      (Scale.sum_mono (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Hom.legal_rank J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J))
         (legal_auto Y J)) (legal_auto u J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lr J) a)) (legal_auto v J))))
         (by exact fun I_1 => plot_fun fun J r x a => legal_auto z J) a)
      (Scale.sum_mono (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Hom.legal_rank J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto X J_1))
         (legal_auto Y J_1)) (legal_auto u J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (Plot.app (lc J_1) a)) (legal_auto v J_1))))
         (by exact fun I => plot_fun fun J_1 r x a => legal_auto z J_1) b)) d

lemma shuffle (a b : G.Integer) (u p v q : X ⟶ₕ Y) :
    u + a • p + b • (v + a • q) = u + b • v + a • (p + b • q) := by
  rw [smul_add,smul_add,smul_comm b]
  abel

/-- Compression: bounding all point samples bounds row capacity of the first
pencil PLUS column capacity of the second pencil. -/
lemma compress {K : NSA.Obj.{0}} [G.Small K] [Nonempty K] [Flat Y]
    (u v p q : X ⟶ₕ Y) (r : I → G.Integer) (c : J → G.Integer)
    (disj : ∀ i j, r i ≠ c j) (t : K → G.Integer) (ht : Function.Injective t)
    (z : G.R)
    (a : ∀ k i, (u + t k • p + r i • (v + t k • q)).rank ≤ z)
    (b : ∀ k j, (u + t k • p + c j • (v + t k • q)).rank ≤ z)
    (d : ∀ k, (v + t k • q).rank ≤ z)
    (lr : Legal r) (lc : Legal c) (lt : Legal t) :
    (G.res (hcard K)-1) *
      ((rows (fun i => u + r i • v) v).rank + (cols (fun j => p + c j • q) q).rank) ≤
      G.res (hcard K) * ((G.res (hcard I) + G.res (hcard J) + 1) * z) := by
  let row (u v : X ⟶ₕ Y) := rows (fun i => u + r i • v) v
  let col (u v : X ⟶ₕ Y) := cols (fun j => u + c j • v) v

  have : Flat (Y.pow I ×ₕ Y) := Flat.instProd
  have hr := (rank_affine (lp := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto (pow X I) J)) (legal_auto (prod (pow Y I) Y) J)) (legal_auto (row u v) J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (legal_hsmul J) (legal_auto (pow X I) J)) (legal_auto (prod (pow Y I) Y) J)) (Plot.app (lt J) a)) (legal_auto (row p q) J))) (row u v) (row p q) t _ (fun _ => rfl) ht).1
  have hc := (rank_affine (lp := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto (prod (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (legal_auto (col u v) J_1)) (Plot.app
    (Plot.app (Plot.app (Plot.app (legal_hsmul J_1) (legal_auto (prod (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (Plot.app (lt J_1) a)) (legal_auto (col p q) J_1))) (col u v) (col p q) t _ (fun _ => rfl) ht).2
  rw [mul_add]
  refine (add_le_add hr hc).trans ?_
  rw [←Scale.sum_const,←Scale.sum_add]
  · refine Scale.sum_mono (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Plot.app (Hom.legal_rank J_1) (legal_auto (pow X I) J_1)) (legal_auto (prod (pow Y I) Y) J_1)) (Plot.app
                                (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto (pow X I) J_1)) (legal_auto (prod (pow Y I) Y) J_1)) (legal_auto (row u v) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J_1)
                                (legal_auto (pow X I) J_1)) (legal_auto (prod (pow Y I) Y) J_1)) (Plot.app (lt J_1) a)) (legal_auto (row p q) J_1))))) (Plot.app (Plot.app (Plot.app (Hom.legal_rank J_1) (legal_auto (prod (pow X J) X) J_1))
      (legal_auto (pow Y J) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto (prod (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (legal_auto (col u v) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
      (legal_hsmul J_1) (legal_auto (prod (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (Plot.app (lt J_1) a)) (legal_auto (col p q) J_1)))))
      (by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto ((Scale.res G ↑(hcard I) + Scale.res G ↑(hcard J) + 1) * z) J_1) fun k => ?_
    dsimp [row,col]
    rw [← row_affine (lp := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J)) (legal_auto Y J)) (legal_auto u J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J)
      (legal_auto X J)) (legal_auto Y J)) (Plot.app (lr J) a)) (legal_auto v J))) (lq := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto X J)) (legal_auto Y J))
                                                                                              (legal_auto p J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (lr J) a))
      (legal_auto q J))) (fun i => u + r i • v) (fun i => p + r i • q),
        ← col_affine (lp := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (legal_auto u J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
          (legal_hsmul J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (Plot.app (lc J_1) a)) (legal_auto v J_1)))
          (lq := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto X J_1)) (legal_auto Y J_1)) (legal_auto p J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J_1)
          (legal_auto X J_1)) (legal_auto Y J_1)) (Plot.app (lc J_1) a)) (legal_auto q J_1))) (fun j => u + c j • v) (fun j => p + c j • q)]
    have h := split_affine (lr := by exact fun I => lr I) (lc := by exact fun I => lc I) (u + t k • p) (v + t k • q) r c disj z
      (a k) (b k) (d k)
    simp only [shuffle (t k) _ u p v q] at h
    exact h
  exacts [fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_rank J) (legal_auto (pow X I) J)) (legal_auto (prod (pow Y I) Y) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J) (legal_auto (pow X I) J))
    (legal_auto (prod (pow Y I) Y) J)) (legal_auto (row u v) J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J) (legal_auto (pow X I) J)) (legal_auto (prod (pow Y I) Y) J)) (Plot.app (lt J) a)) (legal_auto (row p q) J))), fun I =>
    plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Hom.legal_rank J_1) (legal_auto (prod (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_add J_1) (legal_auto (prod
    (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (legal_auto (col u v) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_hsmul J_1) (legal_auto (prod (pow X J) X) J_1)) (legal_auto (pow Y J) J_1)) (Plot.app (lt J_1) a)) (legal_auto
    (col p q) J_1)))]

end Dense
end OAI.NumberTheory.RankCircuits.HX
