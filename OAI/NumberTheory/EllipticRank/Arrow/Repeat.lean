-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.RankCircuits.HX.DescPi
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.Arrow.Subaction

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y : C.Obj}
theorem Links.kernel {f : X ⟶ₕ Y} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : f.Links a b) (hf : f.Bijective) :
    a.ker.dim = b.ker.dim := by
  rw [← hf.1.dim_image]; congr 1
  ext y
  rw [mem_image,mem_ker]
  simp only [mem_ker]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← h.app,hx,apply_zero]
  · obtain ⟨x,rfl⟩ := hf.2 y
    intro e
    refine ⟨x,hf.1 ?_,rfl⟩
    rw [h.app,e,apply_zero]

variable (I : NSA.Obj.{0}) [G.Small I]

/-- Repetition as a block matrix. -/
abbrev many (a : X ⟶ₕ Y) := Hom.block (fun _ : I => a)

@[simp] theorem eval_many (a : X ⟶ₕ Y) {s} (x : (Πₕ _ : I, X).El s) (i) :
    (many I a x).eval i = a (x.eval i) := Hom.eval_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J)
      (hg := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (g:=fun _ => a)

theorem Links.many_maps {a : X ⟶ₕ X} {b : Y ⟶ₕ Y} {f : X ⟶ₕ Y}
    (h : f.Links a b) : (many I f).Links (many I a) (many I b) := by
  unfold Links; ext; simp [h.app]

theorem Links.many_pi {f : I → X ⟶ₕ Y} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : ∀ i, (f i).Links a b) (hf : Legal f) :
    (Hom.pi f).Links a (many I b) := by
  unfold Links; ext x i; exact of_eq_true (Eq.trans (_root_.congr (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (comp_apply (pi f) a x)) i) (eval_pi (_root_.id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El
    (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => legal_auto Y J) (_root_.id fun (I : Probe) => hf I))) ((fun (x_0 : Obs G) (x : El X x_0) => (fun (x_0 : Obs G) => app (h i)) x_0 x) ⊤ x))) (Eq.trans (Eq.trans (congrFun'
    (congrArg El.eval (comp_apply (many I b) (pi f) x)) i) (eval_block (_root_.id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => legal_auto Y J) (_root_.id fun
    (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => legal_auto Y J) (_root_.id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1))
    (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) => legal_auto b J))) (congrArg (apply b) (eval_pi (_root_.id fun (I_1 : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El I) (a : Plot x) =>
    legal_auto Y J) (_root_.id fun (I : Probe) => hf I))))) (eq_self (apply b (apply (f i) x))))

theorem kernel_many (a : X ⟶ₕ Y) :
    (many I a).ker.dim = G.res (hcard I) * a.ker.dim := by
  rw [many, ker_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hg := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (g:=fun _ =>
    a), Obj.Sub.dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hU := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto (ker a) J) (fun _ => a.ker), Scale.sum_const]

instance [X.Lucid] : Lucid (no_index (Πₕ _ : I, X)) := ⟨by
  rw [pi_den,Lucid.den]; simp⟩

instance [X.Whole] : Whole (no_index (Πₕ _ : I, X)) where
  le U := by
    rw [pi_num (by exact fun I_1 => plot_fun fun J r x a => legal_auto X J)]
    apply Zone.le_iff.mpr
    intro x hx
    rw [Zone.mem_pi (hW := by exact fun I_1 => plot_fun fun J r x a => legal_auto X.wire J) (hU := by exact fun I_1 => plot_fun fun J r x a => legal_auto X.num J)]
    intro i
    exact Whole.le X _ (Zone.act_mem_image (Knobs.eval _ i) hx)

variable [X.Whole] [Y.Whole]

theorem byMap_many (f : kx.Arr X.wire Y.wire) :
    (Πₕ _ : I, X).byMap (Πₕ _ : I, Y) (Knobs.block fun _ => f) =
      many I (X.byMap Y f) :=
  Descends.hom_block (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hf := by exact fun I_1 => plot_fun fun J r x a => legal_auto f J) (fun _ =>
    X.descends Y f)

theorem byMap_pair {Z : C.Obj} [Z.Whole]
    (i : kx.Arr X.wire Y.wire) (j : kx.Arr X.wire Z.wire) :
    X.byMap _ (i.pair j) = (X.byMap Y i).pair (X.byMap Z j) := by
  apply Hom.ext; intro; apply El.raw_inj.mp; simp

theorem weight_many (a : X ⟶ₕ Y) {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (h : w a.graph.zone = 0) :
    w (many I a).graph.zone = 0 := by
  let p := (Knobs.block fun _ : I => Knobs.fst X.wire Y.wire).pair
      (Knobs.block fun _ : I => Knobs.snd X.wire Y.wire)
  let u := many I (Hom.fst X Y)
  let v := many I (Hom.snd X Y)
  have wire : (Πₕ _ : I, X ×ₕ Y).byMap _ p = u.pair v := by
    unfold p
    rw [byMap_pair,byMap_many,byMap_many]
    rfl

  let Gs := Obj.Sub.pi fun _ : I => a.graph
  have e : (many I a).graph = (u.pair v).image Gs := by
    ext x
    rw [mem_image]
    constructor
    · intro hx
      have t : many I a x.fst = x.snd := by simpa using hx
      refine ⟨El.pi (fun i => (x.fst.eval i).pair (x.snd.eval i)), ?_, ?_⟩
      · rw [Obj.Sub.mem_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Obj.prod X Y) J) (hU := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.graph J)]
        intro i
        rename_i p4_1 p4_2 p4_3
        refine Eq.mpr (?_ : Sub.contains a.graph (El.eval (El.pi fun (i : NSA.Obj.El I) => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)) i) = (apply a (El.eval (El.fst x) i) = El.eval (El.snd x) i)) (?_ : apply a (El.eval
          (El.fst x) i) = El.eval (El.snd x) i)
        refine _root_.id (?_ : Sub.contains a.graph (El.eval (El.pi fun (i : NSA.Obj.El I) => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)) i) = (apply a (El.eval (El.fst x) i) = El.eval (El.snd x) i))
        refine Eq.trans (?_ : Sub.contains a.graph (El.eval (El.pi fun (i : NSA.Obj.El I) => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)) i) = (apply a (El.fst (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))) = El.snd
          (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)))) (?_ : (apply a (El.fst (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))) = El.snd (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))) = (apply a (El.eval
          (El.fst x) i) = El.eval (El.snd x) i))
        refine Eq.trans (?_ : Sub.contains a.graph (El.eval (El.pi fun (i : NSA.Obj.El I) => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)) i) = Sub.contains a.graph (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)))
          (?_ : Sub.contains a.graph (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)) = (apply a (El.fst (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))) = El.snd (El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))))
        exact congrArg (Sub.contains a.graph) (El.eval_pi (_root_.id fun I_1 => plot_fun fun J r x a => legal_auto (Obj.prod X Y) J) (_root_.id fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (El.legal_pair J)
          (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => p4_1)) (plot_fun fun J_1 r x a => legal_auto X J_1)) (legal_auto (El.fst x) J)) a))
          (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => p4_1)) (plot_fun fun J_1 r x a => legal_auto Y J_1)) (legal_auto (El.snd x) J)) a)))
        exact propext mem_graph
        exact _root_.congr (congrArg Eq (congrArg (apply a) (El.fst_pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)))) (El.snd_pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))
        exact Eq.mp (congrFun' (congrArg Eq (eval_block (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i =>
          instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => X) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
          (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn)
          (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => Y) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
          (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal Y J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => Hom X Y) (internalSpace Dyn) C.zoneSpace (fun i =>
          instLawElInternalSpaceDyn I) (fun i x => instLawZoneSpace) (fun i x => a) fun J r x a_1 => @legal_auto (Hom X Y) C.zoneSpace instLawZoneSpace instAllLegal a J))) (El.eval (El.snd x) i)) (congrArg (fun y => El.eval y i) t)
      · (apply El.ext <;> ext; exacts [(by rename_i p4_1 p4_2 p4_3 p4_4; exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (Eq.trans (congrArg El.fst (pair_apply (many I (fst X Y)) (many I
           (snd X Y)) (El.pi fun i => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)))) (El.fst_pair (apply (many I (fst X Y)) (El.pi fun i => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))) (apply (many I (snd X Y)) (El.pi
           fun i => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)))))) p4_4) (eval_block (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => Obj.prod X Y) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal (Obj.prod X Y) J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod
           (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => X) fun J r x a => @legal_auto (HX.Obj C) (Space.prod
           (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => Hom (Obj.prod X Y) X)
           (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawZoneSpace) (fun i x => fst X Y) fun J r x a => @legal_auto (Hom (Obj.prod X Y) X) C.zoneSpace instLawZoneSpace instAllLegal (fst X Y) J)))
           (Eq.trans (Eq.trans (congrArg (apply (fst X Y)) (El.eval_pi (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => Obj.prod X Y) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal (Obj.prod X Y) J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => El (Obj.prod X Y) ⊤) (internalSpace Dyn)
           (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElWitnessPinSpace) (fun i i_1 => El.pair (El.eval (El.fst x) i_1) (El.eval (El.snd x) i_1)) fun J r x_1 a => (@Plot.app J (fun i => El Y ⊤)
           (fun i x => El (Obj.prod X Y) ⊤) (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤)) (fun i => instLawElWitnessPinSpace) (fun i x => instLawElWitnessPinSpace) (fun i => El.pair (El.eval (El.fst x) (x_1 i))) (@Plot.app J
           (fun i => El X ⊤) (fun i x => El Y ⊤ → El (Obj.prod X Y) ⊤) (Space.witness (C.pinSpace ⊤)) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤))) (fun i => instLawElWitnessPinSpace) (fun i x =>
           instLawForallHom) (fun i => El.pair) (@Plot.app J (fun i => HX.Obj C) (fun i x => El X ⊤ → El x ⊤ → El (Obj.prod X x) ⊤) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (Space.hom (Space.witness
           (C.pinSpace ⊤)) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤)))) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i => @El.pair G kx C ⊤ X) (@Plot.app J (fun i =>
           HX.Obj C) (fun i x => {Y : HX.Obj C} → El x ⊤ → El Y ⊤ → El (Obj.prod x Y) ⊤) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (Space.hom (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))
           (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤))))) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun x => @El.pair G kx C ⊤)
           (El.legal_pair J) (fun i => X) (@legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J) :) (fun i => Y) (@legal_auto (HX.Obj C)
           (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal Y J) :) (fun i => El.eval (El.fst x) (x_1 i)) (@Plot.app J (fun i => NSA.Obj.El I) (fun i x => El X ⊤)
           (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElWitnessPinSpace) (fun i => El.eval (El.fst x)) (@Plot.app J (fun i => El (Obj.pi fun i => X) ⊤) (fun i x =>
           NSA.Obj.El I → El X ⊤) (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))) (fun i => instLawElWitnessPinSpace) (fun i x => instLawForallHom) (fun i => El.eval) (@Plot.app J (fun i =>
           NSA.Obj.El I → HX.Obj C) (fun i x => El (Obj.pi fun i => x i) ⊤ → (i : NSA.Obj.El I) → El (x i) ⊤) (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness
           (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)))) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i => @El.eval G kx C ⊤ I ‹Scale.Small G I›) (@Plot.app J (fun i => Scale.Small G I)
           (fun i x => {X : NSA.Obj.El I → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El I) → El (X i) ⊤) (trivialSpace Unit) (Space.hom (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))))) (fun i => instLawTrivialSpaceUnit (Scale.Small G I)) (fun i x => instLawForallHom)
           (fun i => @El.eval G kx C ⊤ I) (@Plot.app J (fun i => Obj) (fun i x => [inst : Scale.Small G x] → {X : NSA.Obj.El x → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El x) → El (X i) ⊤) (internalSpace Dyn) (Space.hom
           (trivialSpace Unit) (Space.hom (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness
           (C.pinSpace ⊤)))))) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun x => @El.eval G kx C ⊤) (El.legal_eval J) (fun i => I) (@legal_auto (NSA.Obj.El (GermKit.U.standard Type))
           (internalSpace Dyn) (instLawElInternalSpaceDyn (GermKit.U.standard Type)) (NSA.instAllLegalEl (GermKit.U.standard Type)) I J) :) (fun i => ‹Scale.Small G I›) (@plot_proof J (fun i => Scale.Small G I) fun i =>
           ‹Scale.Small G I›) :) (fun i i_1 => X) (@plot_fun J (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I)
           (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => X) fun J_1 r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J_1) :) (fun i => El.fst x) (@legal_auto (El (Obj.pi fun i => X) ⊤) (Space.witness
           (C.pinSpace ⊤)) instLawElWitnessPinSpace Obj.instAllLegalEl (El.fst x) J) :) (fun i => x_1 i) a :) :) (fun i => El.eval (El.snd x) (x_1 i)) (@Plot.app J (fun i => NSA.Obj.El I) (fun i x => El Y ⊤) (internalSpace Dyn)
           (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElWitnessPinSpace) (fun i => El.eval (El.snd x)) (@Plot.app J (fun i => El (Obj.pi fun i => Y) ⊤) (fun i x => NSA.Obj.El I → El Y ⊤)
           (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))) (fun i => instLawElWitnessPinSpace) (fun i x => instLawForallHom) (fun i => El.eval) (@Plot.app J (fun i => NSA.Obj.El I → HX.Obj C)
           (fun i x => El (Obj.pi fun i => x i) ⊤ → (i : NSA.Obj.El I) → El (x i) ⊤) (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom
           (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)))) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i => @El.eval G kx C ⊤ I ‹Scale.Small G I›) (@Plot.app J (fun i => Scale.Small G I) (fun i x =>
           {X : NSA.Obj.El I → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El I) → El (X i) ⊤) (trivialSpace Unit) (Space.hom (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)))
           (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))))) (fun i => instLawTrivialSpaceUnit (Scale.Small G I)) (fun i x => instLawForallHom) (fun i => @El.eval G kx C ⊤ I)
           (@Plot.app J (fun i => Obj) (fun i x => [inst : Scale.Small G x] → {X : NSA.Obj.El x → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El x) → El (X i) ⊤) (internalSpace Dyn) (Space.hom (trivialSpace Unit) (Space.hom
           (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)))))) (fun i =>
           instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun x => @El.eval G kx C ⊤) (El.legal_eval J) (fun i => I) (@legal_auto (NSA.Obj.El (GermKit.U.standard Type)) (internalSpace Dyn)
           (instLawElInternalSpaceDyn (GermKit.U.standard Type)) (NSA.instAllLegalEl (GermKit.U.standard Type)) I J) :) (fun i => ‹Scale.Small G I›) (@plot_proof J (fun i => Scale.Small G I) fun i => ‹Scale.Small G I›) :) (fun i i_1 => Y)
           (@plot_fun J (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
           instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => Y) fun J_1 r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal Y J_1) :)
           (fun i => El.snd x) (@legal_auto (El (Obj.pi fun i => Y) ⊤) (Space.witness (C.pinSpace ⊤)) instLawElWitnessPinSpace Obj.instAllLegalEl (El.snd x) J) :) (fun i => x_1 i) a :) :)))) (fst_apply (El.pair (El.eval (El.fst x) p4_4)
           (El.eval (El.snd x) p4_4)))) (El.fst_pair (El.eval (El.fst x) p4_4) (El.eval (El.snd x) p4_4))))) (El.eval (El.fst x) p4_4)) (eq_self (El.eval (El.fst x) p4_4)))), (by rename_i p4_1 p4_2 p4_3 p4_4; exact of_eq_true (Eq.trans
           (congrFun' (congrArg Eq (Eq.trans (Eq.trans (congrFun' (congrArg El.eval (Eq.trans (congrArg El.snd (pair_apply (many I (fst X Y)) (many I (snd X Y)) (El.pi fun i => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))))
           (El.snd_pair (apply (many I (fst X Y)) (El.pi fun i => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i))) (apply (many I (snd X Y)) (El.pi fun i => El.pair (El.eval (El.fst x) i) (El.eval (El.snd x) i)))))) p4_4) (eval_block
           (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
           instLawProdInternalSpaceDynZoneSpace) (fun i x => Obj.prod X Y) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal
           (Obj.prod X Y) J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I)
           (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => Y) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal Y J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => Hom (Obj.prod X Y) Y) (internalSpace Dyn) C.zoneSpace
           (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawZoneSpace) (fun i x => snd X Y) fun J r x a => @legal_auto (Hom (Obj.prod X Y) Y) C.zoneSpace instLawZoneSpace instAllLegal (snd X Y) J))) (Eq.trans (Eq.trans (congrArg
           (apply (snd X Y)) (El.eval_pi (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i =>
           instLawElInternalSpaceDyn I) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => Obj.prod X Y) fun J r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal (Obj.prod X Y) J) (_root_.id fun I_1 => @plot_fun I_1 (fun i => NSA.Obj.El I) (fun i x => El (Obj.prod X Y) ⊤) (internalSpace Dyn)
           (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElWitnessPinSpace) (fun i i_1 => El.pair (El.eval (El.fst x) i_1) (El.eval (El.snd x) i_1)) fun J r x_1 a => (@Plot.app J (fun i => El Y ⊤)
           (fun i x => El (Obj.prod X Y) ⊤) (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤)) (fun i => instLawElWitnessPinSpace) (fun i x => instLawElWitnessPinSpace) (fun i => El.pair (El.eval (El.fst x) (x_1 i))) (@Plot.app J
           (fun i => El X ⊤) (fun i x => El Y ⊤ → El (Obj.prod X Y) ⊤) (Space.witness (C.pinSpace ⊤)) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤))) (fun i => instLawElWitnessPinSpace) (fun i x =>
           instLawForallHom) (fun i => El.pair) (@Plot.app J (fun i => HX.Obj C) (fun i x => El X ⊤ → El x ⊤ → El (Obj.prod X x) ⊤) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (Space.hom (Space.witness
           (C.pinSpace ⊤)) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤)))) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i => @El.pair G kx C ⊤ X) (@Plot.app J (fun i =>
           HX.Obj C) (fun i x => {Y : HX.Obj C} → El x ⊤ → El Y ⊤ → El (Obj.prod x Y) ⊤) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (Space.hom (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))
           (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.witness (C.pinSpace ⊤))))) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun x => @El.pair G kx C ⊤)
           (El.legal_pair J) (fun i => X) (@legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J) :) (fun i => Y) (@legal_auto (HX.Obj C)
           (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal Y J) :) (fun i => El.eval (El.fst x) (x_1 i)) (@Plot.app J (fun i => NSA.Obj.El I) (fun i x => El X ⊤)
           (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElWitnessPinSpace) (fun i => El.eval (El.fst x)) (@Plot.app J (fun i => El (Obj.pi fun i => X) ⊤) (fun i x =>
           NSA.Obj.El I → El X ⊤) (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))) (fun i => instLawElWitnessPinSpace) (fun i x => instLawForallHom) (fun i => El.eval) (@Plot.app J (fun i =>
           NSA.Obj.El I → HX.Obj C) (fun i x => El (Obj.pi fun i => x i) ⊤ → (i : NSA.Obj.El I) → El (x i) ⊤) (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness
           (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)))) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i => @El.eval G kx C ⊤ I ‹Scale.Small G I›) (@Plot.app J (fun i => Scale.Small G I)
           (fun i x => {X : NSA.Obj.El I → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El I) → El (X i) ⊤) (trivialSpace Unit) (Space.hom (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))))) (fun i => instLawTrivialSpaceUnit (Scale.Small G I)) (fun i x => instLawForallHom)
           (fun i => @El.eval G kx C ⊤ I) (@Plot.app J (fun i => Obj) (fun i x => [inst : Scale.Small G x] → {X : NSA.Obj.El x → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El x) → El (X i) ⊤) (internalSpace Dyn) (Space.hom
           (trivialSpace Unit) (Space.hom (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness
           (C.pinSpace ⊤)))))) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun x => @El.eval G kx C ⊤) (El.legal_eval J) (fun i => I) (@legal_auto (NSA.Obj.El (GermKit.U.standard Type))
           (internalSpace Dyn) (instLawElInternalSpaceDyn (GermKit.U.standard Type)) (NSA.instAllLegalEl (GermKit.U.standard Type)) I J) :) (fun i => ‹Scale.Small G I›) (@plot_proof J (fun i => Scale.Small G I) fun i =>
           ‹Scale.Small G I›) :) (fun i i_1 => X) (@plot_fun J (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I)
           (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => X) fun J_1 r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn)
           (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal X J_1) :) (fun i => El.fst x) (@legal_auto (El (Obj.pi fun i => X) ⊤) (Space.witness
           (C.pinSpace ⊤)) instLawElWitnessPinSpace Obj.instAllLegalEl (El.fst x) J) :) (fun i => x_1 i) a :) :) (fun i => El.eval (El.snd x) (x_1 i)) (@Plot.app J (fun i => NSA.Obj.El I) (fun i x => El Y ⊤) (internalSpace Dyn)
           (Space.witness (C.pinSpace ⊤)) (fun i => instLawElInternalSpaceDyn I) (fun i x => instLawElWitnessPinSpace) (fun i => El.eval (El.snd x)) (@Plot.app J (fun i => El (Obj.pi fun i => Y) ⊤) (fun i x => NSA.Obj.El I → El Y ⊤)
           (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))) (fun i => instLawElWitnessPinSpace) (fun i x => instLawForallHom) (fun i => El.eval) (@Plot.app J (fun i => NSA.Obj.El I → HX.Obj C)
           (fun i x => El (Obj.pi fun i => x i) ⊤ → (i : NSA.Obj.El I) → El (x i) ⊤) (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom
           (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)))) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i => @El.eval G kx C ⊤ I ‹Scale.Small G I›) (@Plot.app J (fun i => Scale.Small G I) (fun i x =>
           {X : NSA.Obj.El I → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El I) → El (X i) ⊤) (trivialSpace Unit) (Space.hom (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)))
           (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤))))) (fun i => instLawTrivialSpaceUnit (Scale.Small G I)) (fun i x => instLawForallHom) (fun i => @El.eval G kx C ⊤ I)
           (@Plot.app J (fun i => Obj) (fun i x => [inst : Scale.Small G x] → {X : NSA.Obj.El x → HX.Obj C} → El (Obj.pi fun i => X i) ⊤ → (i : NSA.Obj.El x) → El (X i) ⊤) (internalSpace Dyn) (Space.hom (trivialSpace Unit) (Space.hom
           (Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace))) (Space.hom (Space.witness (C.pinSpace ⊤)) (Space.hom (internalSpace Dyn) (Space.witness (C.pinSpace ⊤)))))) (fun i =>
           instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun x => @El.eval G kx C ⊤) (El.legal_eval J) (fun i => I) (@legal_auto (NSA.Obj.El (GermKit.U.standard Type)) (internalSpace Dyn)
           (instLawElInternalSpaceDyn (GermKit.U.standard Type)) (NSA.instAllLegalEl (GermKit.U.standard Type)) I J) :) (fun i => ‹Scale.Small G I›) (@plot_proof J (fun i => Scale.Small G I) fun i => ‹Scale.Small G I›) :) (fun i i_1 => Y)
           (@plot_fun J (fun i => NSA.Obj.El I) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
           instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => Y) fun J_1 r x a => @legal_auto (HX.Obj C) (Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) instLawProdInternalSpaceDynZoneSpace Obj.instAllLegal Y J_1) :)
           (fun i => El.snd x) (@legal_auto (El (Obj.pi fun i => Y) ⊤) (Space.witness (C.pinSpace ⊤)) instLawElWitnessPinSpace Obj.instAllLegalEl (El.snd x) J) :) (fun i => x_1 i) a :) :)))) (snd_apply (El.pair (El.eval (El.fst x) p4_4)
           (El.eval (El.snd x) p4_4)))) (El.snd_pair (El.eval (El.fst x) p4_4) (El.eval (El.snd x) p4_4))))) (El.eval (El.snd x) p4_4)) (eq_self (El.eval (El.snd x) p4_4))))])
    · rintro ⟨y,hy,rfl⟩
      suffices many I a (u y) = v y by simpa using this
      rw [Obj.Sub.mem_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Obj.prod X Y) J) (hU := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.graph J)] at hy
      ext i
      simpa [u,v] using hy i
  rw [e,← wire,zone_byMap_image]
  refine le_antisymm ((hw.image_le _ _).trans ?_) (hw.nonneg _)
  rw [Obj.Sub.zone_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Obj.prod X Y) J) (hU := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.graph J) (U:=fun _ : I => a.graph), hw.pi
    (hW := by exact fun I_1 => plot_fun fun J r x a => legal_auto (Obj.prod X Y).wire J) (hU := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.graph.zone J) (fun _ : I => a.graph.zone)]
  simp [h]

end OAI.NumberTheory.RankCircuits.HX.Hom

namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X : C.Obj}
variable {e : (fixed Env)} {S : (Transfer.Prog.readType ((_ : PUnit.{1}) × Env) (fun ρ => Stock (delta% ρ.2).d) (Transfer.Prog.push PUnit.{1} (fun ρ => Env) (fixed Env) Transfer.Prog.empty e))} (a : Action e S X)
variable (I : NSA.Obj.{0}) [G.Small I]

/-- Repeat a housing action. -/
def many : Action e S (Πₕ _ : I, X) where
  scalar s := Hom.many I (a.scalar s)
  gate t := Hom.many I (a.gate t)
  legal_scalar := by unfold Hom.many; exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a =>
                       legal_auto X J_1)) (plot_fun fun J_1 r x a => legal_auto X J_1)) (plot_fun fun J_1 r x_1 a_2 => Plot.app (a.legal_scalar J_1) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  legal_gate := by unfold Hom.many; exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a =>
                     legal_auto X J_1)) (plot_fun fun J_1 r x a => legal_auto X J_1)) (plot_fun fun J_1 r x_1 a_2 => Plot.app (a.legal_gate J_1) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  identity := by ext; simp [a.identity]
  mul f g := by rw [a.mul f g]; ext; simp
  add_scalar f g h := by rw [a.add_scalar f g h]; ext; simp
  add_gate f g h := by rw [a.add_gate f g h]; ext; simp
  post f g := by rw [a.post f g]; ext; simp
  pre f g := by rw [a.pre f g]; ext; simp
  missing f g := by rw [a.missing f g]; ext; simp
  square f g h i j := by
    ext x k; simpa using Hom.congr (a.square f g h i j) (x.eval k)

theorem atKey_many (k) : (a.many I).atKey k = Hom.many I (a.atKey k) := by
  cases k <;> rfl

end OAI.NumberTheory.EllipticRank.Housing.Action
