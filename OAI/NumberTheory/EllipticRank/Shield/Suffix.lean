-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Shield.Probe

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

lemma leak_mono {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}
    {U V W : X.Sub} (h : U ≤ V ⊔ W) :
    U.leak W ≤ V.leak W := by
  apply (Obj.Sub.leak_mono_left h W).trans
  rw [Obj.Sub.sup_leak, sup_idem, Obj.Sub.leak_self, add_zero]

variable [Pages z] (a : Stencil) [z.G.Small a.I]

lemma Q_glue (f : t.Sep.End) (V : t.Sep.Sub)
    (h : ∀ i, ∃ T : t.Sep.Sub, T ≤ t.endSep (a.atTime i) ∧
      T.Free z.B (t.tailMass (a.atTime i)) ∧
      (f.comp (t.P a t.s .sep i)).image T ≤ V) :
    (f.image (t.Q a)).leak t.wall ≤ V.leak t.wall := by
  apply leak_mono
  rw [Hom.image_le_iff]
  intro x hx
  rw [t.mem_Q] at hx
  apply t.map_mem_of_P a t.live z.valid_sep
  intro i
  obtain ⟨T,g,r,k⟩ := h i
  obtain ⟨y,hy,w,hw,e⟩ := Obj.Sub.mem_sup.mp
    (t.return_suffix g r (Hom.mem_preimage.mpr (hx i)))
  rw [show t.P a t.s .sep i x = t.P a t.s .sep i (y+w) by
      rw [e, ← Hom.comp_apply, t.P_idem a t.live z.valid_sep],
    ← Hom.comp_apply, Hom.apply_add]
  exact Obj.Sub.mem_sup.mpr ⟨_, Hom.image_le_iff.mp k hy,
    _, t.late_wall (Hom.apply_mem_rollIm _ hw), rfl⟩

lemma encode_leak (V : t.Sep.Sub) :
    (t.encode.image V).leak t.wall = V.leak t.wall := by
  have h : t.encode.Bijective := t.E_bij t.live z.valid_sep
  simpa only [show t.encode.image t.wall = t.wall from
    t.v_wall ((z.ok_fromInt _).integralAt _) h] using h.1.leak_image V t.wall

section
variable {g : z.branch} {M : z.mat} (piv : t.Pivot g M)
include piv

lemma pivot_Q :
    (t.vert M).image (t.Q a) = t.Q a := by
  refine t.vert_Q a piv.integral piv.bij (fun i => ?_)
  unfold P proj lane vv tile
  rw [← z.verY_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon
      (t.flies ..) (z.fliesV piv.integral ..),
    piv.mask, z.verY_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon
      (z.fliesV piv.integral ..) (t.flies ..)]

omit [z.G.Small a.I] in
lemma pivot_push :
    ((t.br g).comp t.encode).comp (t.vert M) = (t.vert M).comp t.push := by
  have e : t.encode.comp (t.vert M) = (t.vert M).comp t.encode := by
    unfold encode vert
    rw [← z.verY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep
        (t.flies ..) (z.fliesV piv.integral ..),
      piv.encode, z.verY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep
        (z.fliesV piv.integral ..) (t.flies ..)]
  have f : (t.br g).comp (t.vert M) = (t.vert M).comp (t.gw t.s) := by
    have v : z.FliesB t.s t.p .sep .sep (z.vert M) := z.fliesV piv.integral ..
    rw [show t.vert M = z.brY _ _ .sep .sep (z.vert M) by rfl, br,
      ← z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep piv.flies v, piv.cross]
    exact z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep v (t.flies_spin ..)
  rw [Hom.comp_assoc, e, ← Hom.comp_assoc, f, Hom.comp_assoc]

lemma pivot_leak :
    (((t.br g).comp t.encode).image (t.Q a)).leak t.wall =
      (t.push.image (t.Q a)).leak t.wall := by
  nth_rw 1 [← t.pivot_Q a piv]
  nth_rw 1 [← t.v_wall piv.integral piv.bij]
  rw [← Hom.image_comp, t.pivot_push piv, Hom.image_comp, piv.bij.1.leak_image]

end

lemma sleeve_bound (b : Stencil) [z.G.Small b.I]
    (mono : ∀ k, a.depth k ≤ b.depth k)
    (balance : t.fee a ≤ t.cost b)
    {g : z.branch} {M : z.mat} (piv : t.Pivot g M)
    {lo hi : Line z.L} {V W} (sw : t.Sleeve lo hi V W)
    (below : ∀ i, a.depth (t.index i) ≤ hi i)
    (above : ∀ i, lo i ≤ b.depth (t.index i)) :
    ((t.br g).image (t.encode.image W)).leak t.wall ≤
      (t.encode.image V).leak t.wall + (t.vol b - t.vol a) := by
  have hiW : W ≤ t.Q a := by
    rw [Obj.Sub.le_iff]
    intro x hx
    rw [t.mem_Q]
    intro i
    apply Hom.image_le_iff.mp (t.R_endSep _)
    exact Hom.image_le_iff.mp (sw.high (a.switch i) _
      (fun j r => (t.depth a r).symm.trans_le (below j))) hx
  have plain : (t.Q b).leak t.wall ≤ V.leak t.wall := by
    simpa only [show (Hom.id _).image (t.Q b) = t.Q b by ext; simp [Hom.mem_image]] using
      t.Q_glue b (Hom.id _) V (fun i => by
        simpa using sw.low (b.switch i) (b.atTime i) (fun j r =>
          (above j).trans_eq (t.depth b r)))
  rw [← Hom.image_comp, t.encode_leak]
  apply (Obj.Sub.leak_mono_left (Hom.image_mono _ hiW) _).trans
  rw [t.pivot_leak a piv, t.gated_loss]
  rw [t.plain_loss] at plain
  linarith only [t.dim_gap a mono, balance, plain]

end Deck

namespace Deck
variable {z : Plates true} [Pages z] [HIdx z.L] (t : Deck z)

lemma free_endSep (gau : Gauges z) (i) : (t.endSep i).Free z.B (t.tailMass i) := by
  rw [← top_inf_eq (a := t.endSep i)]
  refine Obj.Sub.Free.kernel (t.free_sep le_rfl) (z.resY _ (t.cut i) _ _) ?_
  rw [Hom.image_top, (gau.sep_surj t.live t.has (t.cut_le i)).range]
  exact t.free_sep (t.cut_le i)

lemma gauge_bound (gau : Gauges z)
    (a b : Stencil) [z.G.Small a.I] [z.G.Small b.I]
    (cross : ∀ i j, a.depth i ≤ b.depth j + (i - j)) :
    t.fee b - t.cost a ≤ t.vol b - t.vol a := by
  have mono : ∀ i, a.depth i ≤ b.depth i := by
    intro i; have := cross i i
    generalize a.depth i = x, b.depth i = y at *
    (suffices q0 : ∀ (x y i : ℕ), x ≤ y + (i - i) → x ≤ y from (by
        set_option backward.isDefEq.respectTransparency false in
        have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q26 := (fun (q6 : ShelfModel.Sample → ℕ)
          (q7 : Rep q1 i q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q6 q10 q7 :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat i i) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i - i) _ (fun i => q6 i - q6 i) q9 q12 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat y (i - i)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (y + (i - i)) _ (fun i => q4 i + (q6 i - q6 i)) q8 q14 :);
          have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q25 := (fun (q17 : Reidx q1) (q18 : ∀ (i : ShelfModel.Sample), q2 (q17.run i) ≤ q4 (q17.run i) + (q6 (q17.run i) - q6 (q17.run i))) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _
          (fun i => q4 (q17.run i)) q19 (Rep.reidx q5 q17) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 _ _ _ (q18 q22) :); (Transfer.doneBase q17.stage _
          (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeProof _ _ _ this _ q16 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
        exact Transfer.doneClose _ _ q32); clear i x y this; intro x y i this); omega
  obtain ⟨u,wall,correct⟩ := gau.correct t.f t.label t.k t.live t.has t.tensor
  let f := t.decode.comp u.hom
  have inj : f.Injective :=
    (t.F_bij t.live z.valid_sep).1.comp u.bijective.1
  have wallF : f.image t.wall = t.wall := by
    rw [Hom.image_comp, wall]
    exact t.v_wall ((z.ok_fromInt _).integralAt _) (t.F_bij t.live z.valid_sep)
  suffices (t.push.image (t.Q b)).leak t.wall ≤ (t.Q a).leak t.wall by
    rw [t.gated_loss,t.plain_loss] at this
    linarith only [this,t.dim_gap a mono]
  rw [← inj.leak_image, wallF, ← Hom.image_comp]
  apply t.Q_glue b
  intro j
  refine ⟨_,le_rfl,t.free_endSep gau _,?_⟩
  rw [Hom.image_le_iff]
  intro x hx
  rw [t.mem_Q]
  intro i
  apply Hom.image_le_iff.mp (t.R_endSep _)
  let d := a.atTime i - b.atTime j
  apply z.tailY_anti t.live t.has z.valid_sep
    (show a.atTime i ≤ b.atTime j + d by unfold d; (suffices q0 : ∀ (capture : ℕ → ℕ) (capture_1 : ℕ) (i : Fin capture_1) (capture_2 : ℕ → ℕ) (capture_3 : ℕ)
                                                      (j : Fin capture_3), capture i.val ≤ capture_2 j.val + (capture i.val - capture_2 j.val) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := GermKit.U.standard Type
                                                       have q23 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) a.time (hval i)
                                                       let q26 := Arr (fixed ℕ) (fixed ℕ)
                                                       let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)
                                                       let q34 := Stencil.atTime b j
                                                       let q35 := Stencil.atTime a i - q34
                                                       have q36 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) b.time (hval j)
                                                       have q43 := @instSubHy._proof_1 ℕ instSubNat (Stencil.atTime a i) q34
                                                       have q65 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.tr_std q1 Type ℕ) :); have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q3 (@Transfer.tr_std q1 Type ℕ) :);
                                                         have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :); have q63 := (fun (q6 : ShelfModel.Sample → ℕ → ℕ) (q7 : Rep q1 a.time q6) => have q61 := (fun
                                                         (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 a.n q8) => have q59 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q8 (q10.run i))) (q12 : Rep q10.stage i q11) =>
                                                         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℕ) :);
                                                         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q13 (@Transfer.tr_std q10.stage Type ℕ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) _ _ q14 :); have q57 := (fun (q16 : ShelfModel.Sample → ℕ → ℕ) (q17 : Rep q10.stage b.time q16) => have q55 := (fun (q18 : ShelfModel.Sample → ℕ)
                                                         (q19 : Rep q10.stage b.n q18) => have q53 := (fun (q20 : Reidx q10.stage) (q21 : (i : ShelfModel.Sample) → Fin (q18 (q20.run i))) (q22 : Rep q20.stage j q21) =>
                                                         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type ℕ) :);
                                                         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q24 (@Transfer.tr_std q20.stage Type ℕ) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) q26 _ a.time _ (fun i => q6 (q10.run (q20.run i))) q25 (Rep.reidx (Rep.reidx q7 q10) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _
                                                         (fun i => q8 (q10.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q9 q10) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                         (HFin a.n) _ i _ (fun i => q11 (q20.run i)) q28 (Rep.reidx q12 q20) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ q29 :);
                                                         have q32 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push
                                                         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q26 q31 a.time) (hval i) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q6 (q10.run (q20.run i))⟩) (fun i => (q11
                                                         (q20.run i)).val) q27 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.atTime a i) _ (fun i => q6 (q10.run (q20.run i)) (q11 (q20.run i)).val)
                                                         (@Transfer.Prog.models_empty q20.stage) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q26 _ b.time _ (fun i => q16
                                                         (q20.run i)) q25 (Rep.reidx q17 q20) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b.n _ (fun i => q18 (q20.run i)) (@Transfer.Prog.models_empty q20.stage)
                                                         (Rep.reidx q19 q20) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin b.n) _ j _ q21 q38 q22 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@hval._proof_1 b.n j) _ q39 :); have q41 := (@Transfer.Prog.models_push.{1, 0} q20.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ)
                                                         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q26 q31 b.time) (hval j) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q16 (q20.run i)⟩) (fun i =>
                                                         (q21 i).val) q37 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => q16 (q20.run i) (q21 i).val) (@Transfer.Prog.models_empty q20.stage)
                                                         (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q41) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q43 _ (@Transfer.Prog.models_push _ _ _ _ _ q34 _ _ q33
                                                         (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q41)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q6 (q10.run (q20.run i)) (q11
                                                         (q20.run i)).val - q16 (q20.run i) (q21 i).val) q42 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q34 q35) _ q45 :);
                                                         have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q34 + q35) _ (fun i => q16 (q20.run i) (q21 i).val + (q6 (q10.run (q20.run i)) (q11 (q20.run i)).val - q16
                                                         (q20.run i) (q21 i).val)) q33 q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q47 :); have q51 := (fun (q49 : ShelfModel.Sample) => q0 (q6 (q10.run
                                                         (q20.run q49))) (q8 (q10.run (q20.run q49))) (q11 (q20.run q49)) (q16 (q20.run q49)) (q18 (q20.run q49)) (q21 q49) :); (Transfer.doneBase q20.stage _
                                                         (Transfer.finish _ _ q48 q51) :) :); (Transfer.discharge _ _ (Stencil.I b) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q18
                                                         (@Transfer.Prog.models_empty q10.stage) q19)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ (Line
                                                         (fixed ℕ)) _ _ q15 q57 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q8
                                                         (@Transfer.Prog.models_empty q1) q9)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q61 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q5 q63 :)
                                                       exact Transfer.doneClose _ _ q65); clear j hx i d; intro capture capture i capture capture j); omega)
  rw [← Hom.comp_apply]
  change ((t.lane _ _ _).comp
      ((((t.lane _ _ _).comp _).comp ((t.gw _).comp (t.lane _ _ _))).comp
        (t.lane _ _ _))) x ∈ₕ t.endSep _
  simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc, ← t.lane_mul t.live z.valid_sep, ← t.lane_mul t.live z.valid_sep]
  refine Hom.image_le_iff.mp
    (correct (t.order (a.switch i) (b.switch j) d ?_) _) hx
  intro l r hl hr
  have e := cross (t.index l) (t.index r)
  rw [t.depth a hl, t.depth b hr] at e
  unfold d; (suffices q0 : ∀ (capture : ℕ → ℕ) (capture_1 : ℕ) (i : Fin capture_1) (capture_2 : ℕ → ℕ) (capture_3 : ℕ) (j : Fin capture_3) (capture_4 : Type) (capture_5 : capture_4 → ℕ)
               (l r : capture_4), capture i.val ≤ capture_2 j.val + (capture_5 l - capture_5 r) → capture i.val - capture_2 j.val ≤ capture_5 l - capture_5 r from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 _ _
                let q2 := GermKit.U.standard Type
                let q25 := z.L
                have q38 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) a.time (hval i)
                let q42 := Arr (fixed ℕ) (fixed ℕ)
                let q49 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q2 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q2 Transfer.Prog.empty (fixed ℕ)) (fixed ℕ)
                let q50 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q42 q49 a.time
                let q53 := Stencil.atTime b j
                let q54 := ieval t.index l
                let q55 := ieval t.index r
                let q56 := q54 - q55
                have q57 := @ieval._proof_1 (fixed ℕ) (fixed ℕ) b.time (hval j)
                let q64 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q42 q49 b.time
                let q69 := Arr q25 (fixed ℕ)
                have q84 := @instSubHy._proof_1 ℕ instSubNat (Stencil.atTime a i) q53
                have q133 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℕ) :);
                  have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q3 (@Transfer.tr_std q1 Type ℕ) :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q4 :); have q131 := (fun
                  (q6 : ShelfModel.Sample → ℕ → ℕ) (q7 : Rep q1 a.time q6) => have q129 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 a.n q8) => have q127 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q8 (q10.run i)))
                  (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℕ) :);
                  have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q13 (@Transfer.tr_std q10.stage Type ℕ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
                  have q125 := (fun (q16 : ShelfModel.Sample → ℕ → ℕ) (q17 : Rep q10.stage b.time q16) => have q123 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q10.stage b.n q18) => have q121 := (fun (q20 : Reidx q10.stage)
                  (q21 : (i : ShelfModel.Sample) → Fin (q18 (q20.run i))) (q22 : Rep q20.stage j q21) => have q119 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q20.stage q25 q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                  Type) q2 _ q25 _ q23 (@Transfer.Prog.models_empty q20.stage) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q26 (@Transfer.tr_std q20.stage Type ℕ) :);
                  have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q118 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → q23 (q29.run i) → ℕ) (q31 : Rep q29.stage t.index q30) =>
                  have q116 := (fun (q32 : Reidx q29.stage) (q33 : (i : ShelfModel.Sample) → q23 (q29.run (q32.run i))) (q34 : Rep q32.stage l q33) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q10) q20) q29) q32 :);
                  have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q10) q20) q29) q32 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q20) q29) q32 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q20) q29) q32 :);
                  have q114 := (fun (q35 : Reidx q32.stage) (q36 : (i : ShelfModel.Sample) → q23 (q29.run (q32.run (q35.run i)))) (q37 : Rep q35.stage r q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _
                  (fun i => ℕ) (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage Type ℕ) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q40
                  (@Transfer.tr_std q35.stage Type ℕ) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q42 _ a.time _ (fun i => q6 (q10.run (q20.run (q29.run (q32.run (q35.run i)))))) q41 (Rep.reidx q39 q35) :);
                  have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a.n _ (fun i => q8 (q10.run (q20.run (q29.run (q32.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q44 q35) :);
                  have q46 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q11 q12 q20) q29) q32) q35 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a.n) _ i _ (fun i => q11 (q20.run
                  (q29.run (q32.run (q35.run i))))) q45 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ q47 :); have q51 := (@Transfer.Prog.models_push q35.stage
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) q50 (hval i) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q6 (q10.run (q20.run (q29.run (q32.run (q35.run i)))))⟩) (fun i => (q11 (q20.run
                  (q29.run (q32.run (q35.run i))))).val) q43 q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.atTime a i) _ (fun i => q6 (q10.run (q20.run (q29.run (q32.run (q35.run i))))) (q11 (q20.run
                  (q29.run (q32.run (q35.run i))))).val) (@Transfer.Prog.models_empty q35.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q51) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q42 _ b.time _ (fun i => q16
                  (q20.run (q29.run (q32.run (q35.run i))))) q41 (Rep.reidx q58 q35) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b.n _ (fun i => q18 (q20.run (q29.run (q32.run (q35.run i)))))
                  (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q60 q35) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin b.n) _ j _ (fun i => q21 (q29.run (q32.run (q35.run i)))) q61 (@Rep.reidx _ _ _ j _
                  (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q21 q22 q29) q32) q35) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 b.n j) _ q62 :); have q65 := (@Transfer.Prog.models_push q35.stage
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) q64 (hval j) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q16 (q20.run (q29.run (q32.run (q35.run i))))⟩) (fun i => (q21 (q29.run (q32.run
                  (q35.run i)))).val) q59 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q53 _ (fun i => q16 (q20.run (q29.run (q32.run (q35.run i)))) (q21 (q29.run (q32.run (q35.run i)))).val)
                  (@Transfer.Prog.models_empty q35.stage) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q65) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q25 _ (fun i => q23 (q29.run (q32.run (q35.run i))))
                  (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q2 _ _ _ (@Rep.reidx _ q2 _ _ _ (@Rep.reidx _ q2 _ _ q23 q24 q29) q32) q35) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i =>
                  ℕ) q67 (@Transfer.tr_std q35.stage Type ℕ) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q69 _ t.index _ (fun i => q30 (q32.run (q35.run i))) q68 (@Rep.reidx _ _ _ t.index _
                  (@Rep.reidx _ _ _ t.index q30 q31 q32) q35) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q25 _ l _ (fun i => q33 (q35.run i)) q70 (Rep.reidx q34 q35) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@ieval._proof_1 q25 (fixed ℕ) t.index l) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ (fun i => q30 (q32.run (q35.run i)) (q33 (q35.run i)))
                  (@Transfer.Prog.models_empty q35.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q25 _ r _ q36 q70 q37 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q25
                  (fixed ℕ) t.index r) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q55 _ (fun i => q30 (q32.run (q35.run i)) (q36 i)) q73 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@instSubHy._proof_1 ℕ instSubNat q54 q55) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _ (fun i => q30 (q32.run (q35.run i)) (q33 (q35.run i)) - q30 (q32.run (q35.run i))
                  (q36 i)) q66 q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q53 q56) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q53 + q56) _ (fun i => q16 (q20.run
                  (q29.run (q32.run (q35.run i)))) (q21 (q29.run (q32.run (q35.run i)))).val + (q30 (q32.run (q35.run i)) (q33 (q35.run i)) - q30 (q32.run (q35.run i)) (q36 i))) q52 q79 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                  ρ.1.2 ≤ ρ.2) _ _ q80 :); have q113 := (fun (q82 : Reidx q35.stage) (q83 : ∀ (i : ShelfModel.Sample), q6 (q10.run (q20.run (q29.run (q32.run (q35.run (q82.run i)))))) (q11 (q20.run (q29.run (q32.run (q35.run
                  (q82.run i)))))).val ≤ q16 (q20.run (q29.run (q32.run (q35.run (q82.run i))))) (q21 (q29.run (q32.run (q35.run (q82.run i))))).val + (q30 (q32.run (q35.run (q82.run i))) (q33 (q35.run (q82.run i))) - q30 (q32.run (q35.run
                  (q82.run i))) (q36 (q82.run i)))) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q82.stage) (@Transfer.tr_std q82.stage Type ℕ) :);
                  have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q85 (@Transfer.tr_std q82.stage Type ℕ) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q42 _ a.time _ (fun i => q6
                  (q10.run (q20.run (q29.run (q32.run (q35.run (q82.run i))))))) q86 (Rep.reidx (Rep.reidx q39 q35) q82) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a.n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q82.stage) (@Rep.reidx _ _ _ a.n _ (Rep.reidx q44 q35) q82)) (@Rep.reidx _ _ _ i _ q46 q82)) :);
                  have q89 := (@Transfer.Prog.models_push q82.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) q50 (hval i) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q6 (q10.run (q20.run (q29.run
                  (q32.run (q35.run (q82.run i))))))⟩) (fun i => (q11 (q20.run (q29.run (q32.run (q35.run (q82.run i)))))).val) q87 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.atTime a i) _ (fun i =>
                  q6 (q10.run (q20.run (q29.run (q32.run (q35.run (q82.run i)))))) (q11 (q20.run (q29.run (q32.run (q35.run (q82.run i)))))).val) (@Transfer.Prog.models_empty q82.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q89) :);
                  have q91 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q21 q22 q29) q32) q35) q82 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b.n _ (fun i => q18 (q20.run (q29.run
                  (q32.run (q35.run (q82.run i)))))) (@Transfer.Prog.models_empty q82.stage) (@Rep.reidx _ _ _ b.n _ (Rep.reidx q60 q35) q82) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin b.n) _ j _ (fun i => q21
                  (q29.run (q32.run (q35.run (q82.run i))))) q92 q91 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 b.n j) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q42 _ b.time _ (fun i =>
                  q16 (q20.run (q29.run (q32.run (q35.run (q82.run i)))))) q86 (@Rep.reidx _ _ _ b.time _ (Rep.reidx q58 q35) q82) :); have q96 := (@Transfer.Prog.models_push q82.stage
                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) q64 (hval j) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, ℕ⟩, q16 (q20.run (q29.run (q32.run (q35.run (q82.run i)))))⟩) (fun i => (q21 (q29.run
                  (q32.run (q35.run (q82.run i))))).val) q95 q94 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q53 _ (fun i => q16 (q20.run (q29.run (q32.run (q35.run (q82.run i))))) (q21 (q29.run (q32.run (q35.run
                  (q82.run i))))).val) q90 (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q96) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Stencil.atTime a i - q53) _ (fun i => q6 (q10.run (q20.run (q29.run (q32.run
                  (q35.run (q82.run i)))))) (q11 (q20.run (q29.run (q32.run (q35.run (q82.run i)))))).val - q16 (q20.run (q29.run (q32.run (q35.run (q82.run i))))) (q21 (q29.run (q32.run (q35.run (q82.run i))))).val)
                  (@Transfer.Prog.models_empty q82.stage) (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q97) :); have q99 := (Rep.reidx (@Rep.reidx _ q2 _ _ _ (@Rep.reidx _ q2 _ _ _ (@Rep.reidx _ q2 _ _ q23 q24 q29) q32) q35) q82 :);
                  have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q2 _ q25 _ (fun i => q23 (q29.run (q32.run (q35.run (q82.run i))))) (@Transfer.Prog.models_empty q82.stage) q99 :); have q101 := (Transfer.Prog.models_push _
                  (fun ρ => Type) q2 _ (fixed ℕ) _ (fun i => ℕ) q100 (@Transfer.tr_std q82.stage Type ℕ) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q69 _ t.index _ (fun i => q30 (q32.run (q35.run
                  (q82.run i)))) q101 (@Rep.reidx _ _ _ t.index _ (@Rep.reidx _ _ _ t.index _ (@Rep.reidx _ _ _ t.index q30 q31 q32) q35) q82) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q25 _ l _ (fun i => q33 (q35.run
                  (q82.run i))) q102 (Rep.reidx (Rep.reidx q34 q35) q82) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q25 (fixed ℕ) t.index l) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ q54 _ (fun i => q30 (q32.run (q35.run (q82.run i))) (q33 (q35.run (q82.run i)))) (@Transfer.Prog.models_empty q82.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q55 _
                  (fun i => q30 (q32.run (q35.run (q82.run i))) (q36 (q82.run i))) q105 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@ieval._proof_1 q25 (fixed ℕ) t.index r) _ (@Transfer.Prog.models_push _ _ _ q25 _ r _ _ q102
                  (@Rep.reidx _ q25 _ r q36 q37 q82))) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q54 q55) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q56 _
                  (fun i => q30 (q32.run (q35.run (q82.run i))) (q33 (q35.run (q82.run i))) - q30 (q32.run (q35.run (q82.run i))) (q36 (q82.run i))) q98 q107 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q108 :);
                  have q111 := (fun (q110 : ShelfModel.Sample) => q0 _ _ _ _ _ _ _ _ _ _ (q83 q110) :); (Transfer.doneBase q82.stage _ (Transfer.finish _ _ q109 q111) :) :); (Transfer.dischargeProof _ _ _ e _ q81 q113 :) :);
                  (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q2 _ _ _ (@Rep.reidx _ q2 _ _ q23 q24 q29) q32) q114 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q2 _ _ q23 q24 q29) q116 :) :); (Transfer.discharge _ _
                  (Line q25) _ _ q28 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20.stage (Type 1) Type) q119 :) :); (Transfer.discharge _ _ (Stencil.I b) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q18 (@Transfer.Prog.models_empty q10.stage) q19)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q123 :) :);
                  (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q15 q125 :) :); (Transfer.discharge _ _ (Stencil.I a) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q8
                  (@Transfer.Prog.models_empty q1) q9)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q129 :) :); (Transfer.dischargeFixed _ _ (Line (fixed ℕ)) _ _ q5 q131 :)
                exact Transfer.doneClose _ _ q133); clear j hx i d l r hl hr e; intro capture capture i capture capture j capture capture l r e); omega
