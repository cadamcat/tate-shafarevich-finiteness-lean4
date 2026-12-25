-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotBasic
public import OAI.NumberTheory.RankCircuits.HX.BarProduct

/-!
# Products of hot links
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M} {X Y Z : H.Obj} {x y z : Tower M}



theorem Bar.prod (h : Bar B X) (k : Bar B Y) : Bar B (X ×ₕ Y) := by
  obtain ⟨a,u,ha⟩ := h
  obtain ⟨b,v,hb⟩ := k
  exact ⟨a+b,u.prod v,by (set_option backward.isDefEq.respectTransparency false in
                          have q3 := @Scale.instIsStrictOrderedRingR G
                          let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                          let q5 := Tropic.Step.one q4
                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                          let q9 := Tropic.Step.two q4
                          have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => a + b) (Tropic.fork q4 2 (fun h => b) fun h => a) }) 3 a 7 rfl rfl
                          have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => a + b) (Tropic.fork q4 2 (fun h => b) fun h => a) }) 2 b 7 rfl rfl
                          have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => a + b) (Tropic.fork q4 2 (fun h => b) fun h => a) }) 1 (a + b) 7 rfl rfl
                          have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl (Scale.R G) (a + b))
                          have q14 := Tropic.Lin.ofZero _ _ false (a + b) _ (Tropic.Lin.rzNeg _ _ _ q13)
                          have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => a + b) (Tropic.fork q4 2 (fun h => b) fun h => a) }) 0 q5 7 rfl rfl
                          have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => a + b) (Tropic.fork q4 2 (fun h => b) fun h => a) }) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                          have q28 := fun (q1 : ¬Grow 2 (a + b) 1) => have q18 := (fun (q15 : Tropic.Cmp q4 q9 (a + b) a) => have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q9 q9 a _ q10 q5 _
                            (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) ha (@Tropic.Step.cmp_link q4 q9 _ a q15 (@Tropic.Step.cmp_z q4 q9 _ q5 q1)) (@Tropic.Mag.rootMark q4 q9)) _ (@Tropic.Mag.weak q4 _ q9 q9 _ _ q12 a _ q10 q15
                            (@Tropic.Step.cmp_z q4 q9 _ q5 q1) (@Tropic.Mag.rootMark q4 q9)) :); have q17 := (Tropic.Mag.forceOut _ _ _ q9 _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q12 q1 q7 _ q16
                            (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q21 := (fun (q8 : ¬Tropic.Cmp q4 q9 (a + b) b) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q8) :); (Tropic.Lin.finish _ _ _ _ false _
                            (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 q9 (a + b) q5 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 q9 (a + b) q5 q1) :); have q24 := (Tropic.Mag.weak _ _ _ q9 _ _ q11 _ _ q23 hb q22 (Tropic.Mag.rootMark q4 q9) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _
                            (@Tropic.Mag.weak q4 _ q9 q9 _ _ q12 b _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 q9 (a + b) q5 q1) (Tropic.Mag.rootMark q4 q9)) :);
                            have q27 := (Tropic.Mag.forceOut _ _ _ q9 _ _ q23 _ _ q12 q1 q7 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                          exact Classical.byContradiction q28)⟩

namespace Heat.Link

variable (l : P.Link X x) (m : P.Link Y y)
open HX.Hom (fst snd inl inr)

theorem map_after (n : P.Link Z z) (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (u) :
    m.map n g (l.map m f u) = l.map n (g.comp f) u := by
  rw [l.map_comp m n]; rfl

section
variable (n : P.Link (X ×ₕ Y) z)

def π : z ⟶ₜ x ×ₜ y :=
  (n.map l (fst X Y)).prod (n.map m (snd X Y))

def ι : x ×ₜ y ⟶ₜ z :=
  (l.map n (inl X Y)).comp (x.fst y) + (m.map n (inr X Y)).comp (x.snd y)

theorem ι_π (w) : ι l m n (π l m n w) = w := by
  have e : (inl X Y).comp (fst X Y) + (inr X Y).comp (snd X Y) = HX.Hom.id _ := by
    ext <;> simp
  simp only [ι,π,Tower.Hom.add_apply,Tower.Hom.comp_apply,Tower.Hom.prod_apply,
    Tower.fst_apply,Tower.snd_apply]
  rw [map_after,map_after,← Tower.Hom.add_apply,← map_add,e,map_id]; rfl

theorem π_pair {W : H.Obj} {w} (k : P.Link W w) (f : W ⟶ₕ X) (g : W ⟶ₕ Y) (u) :
    π l m n (k.map n (f.pair g) u) = (k.map l f u,k.map m g u) := by
  have a : (fst X Y).comp (f.pair g) = f := by ext; simp
  have b : (snd X Y).comp (f.pair g) = g := by ext; simp
  rw [π,Tower.Hom.prod_apply,map_after,map_after,a,b]

theorem π_inl (u) : π l m n (l.map n (inl X Y) u) = (u,0) := by
  rw [show inl X Y = (HX.Hom.id X).pair 0 from by ext <;> simp,π_pair,map_id,map_zero]
  rfl

theorem π_inr (u) : π l m n (m.map n (inr X Y) u) = (0,u) := by
  rw [show inr X Y = HX.Hom.pair 0 (HX.Hom.id Y) from by ext <;> simp,π_pair,map_id,map_zero]
  rfl

theorem π_ι (p) : π l m n (ι l m n p) = p := by
  rw [ι,Tower.Hom.add_apply,Tower.Hom.comp_apply,Tower.Hom.comp_apply,_root_.map_add,
    π_inl,π_inr]
  exact Prod.ext (add_zero _) (zero_add _)

end

def prod : P.Link (X ×ₕ Y) (x ×ₜ y) :=
  let n := P.root _ (l.bar.prod m.bar)
  ⟨n.bar,⟨π l m n,ι l m n,ι_π l m n,π_ι l m n⟩⟩

private theorem π_prod (p) : π l m (l.prod m) p = p :=
  π_ι l m (P.root _ (l.bar.prod m.bar)) p

theorem map_fst : (l.prod m).map l (fst X Y) = x.fst y := by
  ext p; exact congrArg Prod.fst (π_prod l m p)

theorem map_snd : (l.prod m).map m (snd X Y) = x.snd y := by
  ext p; exact congrArg Prod.snd (π_prod l m p)

theorem map_inl : l.map (l.prod m) (inl X Y) = x.inl y := by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_inl ..)

theorem map_inr : m.map (l.prod m) (inr X Y) = x.inr y := by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_inr ..)

theorem map_pair (k : P.Link Z z) (f : Z ⟶ₕ X) (g : Z ⟶ₕ Y) :
    k.map (l.prod m) (f.pair g) = (k.map l f).prod (k.map m g) := by
  apply Tower.Hom.ext
  intro u
  exact (π_prod l m _).symm.trans (π_pair ..)

theorem base_prod : (l.prod m).base = l.base.prod m.base := by
  apply le_antisymm
  · intro p hp
    have a := (l.prod m).sends l (fst X Y) hp
    have b := (l.prod m).sends m (snd X Y) hp
    rw [map_fst] at a; rw [map_snd] at b; exact ⟨a,b⟩
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    have a := l.sends (l.prod m) (inl X Y) hu
    have b := m.sends (l.prod m) (inr X Y) hv
    rw [map_inl] at a; rw [map_inr] at b
    have eq : (u,v) = x.inl y u + x.inr y v :=
      (Prod.ext (add_zero _) (zero_add _)).symm
    rw [eq]
    exact Lat.add_mem _ a b

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
