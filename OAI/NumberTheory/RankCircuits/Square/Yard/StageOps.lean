-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Yard.Stage
public import OAI.NumberTheory.RankCircuits.HX.DescPi
public import OAI.NumberTheory.RankCircuits.HX.RollOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Yard.Stage

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {A B : κC.Wire} {X Y : C.Obj}
  (s : Stage A X) (t : Stage B Y)

abbrev prod : Stage (Knobs.prod A B) (X ×ₕ Y) :=
  .ofProj (s.src ×ₕ t.src) (s.proj.prod t.proj)

theorem legal_prod : Legal (@prod G _ C) := by unfold prod; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                 fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (legal_ofProj J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a J_5)
                                                 (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                 (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))
                                                 (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app
                                                 (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app
                                                 (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app
                                                 (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_3 J_5)
                                                 (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_5) (Plot.app
  (Plot.app (Gate.legal_obj J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (legal_gate J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5))))) a_5)) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (legal_proj J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
  (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app
  (Plot.app (Plot.app (legal_proj J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))

theorem pull_prod (U : X.Sub) (V : Y.Sub) :
    (s.prod t).pull (U.prod V) = (s.pull U).prod (t.pull V) := by
  change ((s.proj.prod t.proj).preimage _).zone =
    ((s.proj.preimage U).prod (t.proj.preimage V)).zone
  congr 1
  ext; simp

theorem prod_bot :
    (s.prod t).pull ⊥ = (s.pull ⊥).prod (t.pull ⊥) := by
  rw [← pull_prod]
  congr 1

theorem prod_top :
    (s.prod t).pull ⊤ = (s.pull ⊤).prod (t.pull ⊤) := by
  rw [← pull_prod]
  congr 1

theorem Good.prod {s : Stage A X} {t : Stage B Y} (hs : s.Good) (ht : t.Good) :
    (s.prod t).Good := by
  change (s.proj.prod t.proj).Surjective
  intro o y
  obtain ⟨a,ha⟩ := hs y.fst
  obtain ⟨b,hb⟩ := ht y.snd
  exact ⟨a.pair b, by simp [ha,hb]⟩

theorem maps_fst : (s.prod t).Maps s (Knobs.fst A B) (Hom.fst X Y) :=
  ⟨.fst s.src t.src, by
    change s.proj.comp (Hom.fst s.src t.src) = (Hom.fst ..).comp (s.proj.prod t.proj)
    ext; simp⟩

theorem maps_snd : (s.prod t).Maps t (Knobs.snd A B) (Hom.snd X Y) :=
  ⟨.snd s.src t.src, by
    change t.proj.comp (Hom.snd s.src t.src) = (Hom.snd ..).comp (s.proj.prod t.proj)
    ext; simp⟩

theorem maps_inl : s.Maps (s.prod t) (Knobs.inl A B) (Hom.inl X Y) :=
  ⟨.inl s.src t.src, by
    change (s.proj.prod t.proj).comp (Hom.inl s.src t.src) = _
    ext <;> simp⟩

theorem maps_inr : t.Maps (s.prod t) (Knobs.inr A B) (Hom.inr X Y) :=
  ⟨.inr s.src t.src, by
    change (s.proj.prod t.proj).comp (Hom.inr s.src t.src) = _
    ext <;> simp⟩

section

variable {I : NSA.Obj.{0}} [G.Small I] {W : I → κC.Wire} {M : I → C.Obj}
  (P : ∀ i, Stage (W i) (M i))

abbrev pi : Stage (Knobs.pi W) (Πₕ i, M i) :=
  .ofProj (Πₕ i, (P i).src) (Hom.block fun i => (P i).proj)

omit [G.Small I] in
theorem legal_pi : Legal (@pi G _ C) := by unfold pi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app (Plot.app
                                             (Plot.app (legal_ofProj J_4) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                             (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app
                                             (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                             (plot_id J_5))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app
                                             (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a)))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                             (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1
                                             (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                             (plot_id J_5)))) a))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app
  (Plot.app (legal_src J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app
  (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a))) (Plot.app
  (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (legal_proj J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a))
  (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a)))

theorem pull_pi (U : ∀ i, (M i).Sub)
    (hw : Legal W) (hm : Legal M) (hp : Legal P)
    (hu : Legal U) :
    (pi P).pull (Sub.pi U) = Zone.pi fun i => (P i).pull (U i) := by
  change ((Hom.block fun i => (P i).proj).preimage _).zone = _
  rw [Hom.preimage_block_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app
    (hp J) a))) (hB := by exact fun I => hm I) (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_proj J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))
    (hV := by exact fun I => hu I), Sub.zone_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app
    (hm J) a)) (Plot.app (hp J) a))) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app
                                                 (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a)))) (Plot.app (hm J) a)) (Plot.app (Plot.app (Plot.app (legal_proj J) (Plot.app (hw J) a)) (Plot.app (hm J) a))
                                                 (Plot.app (hp J) a))) (Plot.app (hu J) a))]
  rfl

theorem pi_bot
    (hw : Legal W) (hm : Legal M) (hp : Legal P) :
    (pi P).pull ⊥ = Zone.pi fun i => (P i).pull ⊥ := by
  simpa using pull_pi (hw := by exact fun I => hw I) (hm := by exact fun I => hm I) (hp := by exact fun I => hp I) (hu := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_bot J) (Plot.app (hm J) a)) P (fun _ => ⊥)

theorem pi_top
    (hw : Legal W) (hm : Legal M) (hp : Legal P) :
    (pi P).pull ⊤ = Zone.pi fun i => (P i).pull ⊤ := by
  exact Eq.mp
          (congrFun' (congrArg Eq (congrArg (pull (pi P)) (Sub.pi_top (id fun I => hm I))))
            (Zone.pi fun i => pull (P i) ⊤))
          (pull_pi P (fun x => ⊤) (fun I => hw I) (fun I => hm I) (fun I => hp I) fun I_1 =>
            plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (hm J) a))

theorem good_pi (h : ∀ i, (P i).Good)
    (hw : Legal W) (hm : Legal M) (hp : Legal P) :
    (pi P).Good := by
  change (Hom.block fun i => (P i).proj).Surjective
  rw [← Hom.range_eq_top_iff, Hom.range_block (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app
    (hm J) a)) (Plot.app (hp J) a))) (hB := by exact fun I => hm I) (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_proj J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))]
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans
                  (congrArg Sub.pi (funext fun i => (fun i => (fun i => Hom.Surjective.range (h i)) i) i))
                  (Sub.pi_top (id fun I => hm I))))
              ⊤)
            (eq_self ⊤))

theorem maps_eval (i : I)
    (hw : Legal W) (hm : Legal M) (hp : Legal P) :
    (pi P).Maps (P i) (Knobs.eval W i) (Hom.eval M i) :=
  ⟨.eval (fun j => (P j).src) i, by
    change (P i).proj.comp (Hom.eval (fun j => (P j).src) i) =
      (Hom.eval M i).comp (Hom.block fun j => (P j).proj)
    ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Eq (Hom.comp_apply (P i).proj (Hom.eval (fun j => src (P j)) i) p4_2)) (Eq.trans (Hom.comp_apply (Hom.eval M i) (Hom.block fun j => (P j).proj) p4_2) (Hom.eval_block
      (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))) (id fun I => hm I) (id
      fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_proj J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))))) (eq_self (Hom.apply (P i).proj (El.eval p4_2 i)))))⟩

theorem maps_single (i : I)
    (hw : Legal W) (hm : Legal M) (hp : Legal P) :
    (P i).Maps (pi P) (Knobs.single W i) (Hom.single M i) := by
  have h := Descends.single (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a)) (fun j => (P j).src) i
  refine ⟨h,?_⟩
  change (Hom.block fun j => (P j).proj).comp h.hom = _
  have g : h.hom = Hom.single (fun j => (P j).src) i :=
    Descends.hom_single (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a)) (i := i) (A := fun j => (P j).src)
  rw [g]
  ext x j
  by_cases e : j = i
  · subst j; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Eq.trans (congrFun (congrArg El.eval (Hom.comp_apply (Hom.block fun j => (P j).proj) (Hom.single (fun j => src (P j)) i) x)) i) (Hom.eval_block (id fun I_1 => plot_fun
    fun J r x a => Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))) (id fun I => hm I) (id fun I_1 => plot_fun
    fun J r x a => Plot.app (Plot.app (Plot.app (legal_proj J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a)))) (congrArg (Hom.apply (P i).proj) (Hom.eval_single_self (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app
    (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))))))) (Eq.trans (congrFun (congrArg El.eval (Hom.comp_apply (Hom.single M i)
    (P i).proj x)) i) (Hom.eval_single_self (id fun I => hm I)))) (eq_self (Hom.apply (P i).proj x)))
  · exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Eq.trans (congrFun (congrArg El.eval (Hom.comp_apply (Hom.block fun j => (P j).proj) (Hom.single (fun j => src (P j)) i) x)) j) (Hom.eval_block (id fun I_1 => plot_fun
    fun J r x a => Plot.app (Plot.app (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))) hm (id fun I_1 => plot_fun fun J r x a => Plot.app
    (Plot.app (Plot.app (legal_proj J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a)))) (Eq.trans (congrArg (Hom.apply (P j).proj) (Hom.eval_single_of_ne e (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app
    (Gate.legal_obj J) (Plot.app (hw J) a)) (Plot.app (Plot.app (Plot.app (legal_gate J) (Plot.app (hw J) a)) (Plot.app (hm J) a)) (Plot.app (hp J) a))))) (Hom.apply_zero (P j).proj)))) (Eq.trans (congrFun (congrArg El.eval (Hom.comp_apply
    (Hom.single M i) (P i).proj x)) j) (Hom.eval_single_of_ne e hm))) (eq_self 0))

end

theorem Good.dim_roll [C.Rolls] {s : Stage A X} (hs : s.Good)
    (U : X.Sub) (b : G.R) :
    (U.roll b).dim = ((s.pull U).roll b).leak (s.pull ⊥) := by
  unfold pull
  have e (R S : s.src.Sub) : (R.zone.roll b).leak S.zone = (R.roll b).leak S := by
    rw [← Sub.leak_zone,Sub.zone_roll,Zone.leak_eq, Zone.leak_eq,
      sup_assoc, sup_eq_right.mpr S.lo]
  rw [e, ← s.proj.leak_image,
    s.proj.image_roll, hs.image_preimage, Sub.leak_bot]

end Yard.Stage
end OAI.NumberTheory.RankCircuits.Square
