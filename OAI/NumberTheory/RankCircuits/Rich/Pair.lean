-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair
public import OAI.NumberTheory.RankCircuits.Rich.Lift
public import OAI.NumberTheory.RankCircuits.Rich.Cone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

theorem twoway_tr (hx : Richly x) :
    TwoWay (fun i => (x i).tr) := by
  unfold tr
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q7 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : Richly q4) => @Sub.twoway_dim _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ v
     (@petit_ambient G κ C I v x hx) q1 q2 q3) q5
   exact @twoway_lift _ _ _ qi1 _ _ _ (fun i => Sub.dim) hx q7)

theorem twoway_over (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).over (y i)) := by
  unfold over
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q9 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q6 : Richly q4) (q7 : Richly q5) =>
     @Sub.twoway_leak _ _ _ qi1 _ _ _ _ (@Petit.pull I _ _ _ v (@petit_ambient G κ C I v x hx) q1 q2 q3) q6 q7
   exact @twoway_cross _ _ _ qi1 _ _ _ _ _ qi1 _ _ (fun i => Sub.leak) hx hy q9)

theorem twoway_d₁ (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).d₁ (y i)) := by unfold d₁; (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       exact TwoWay.add (@twoway_over _ _ _ qi1 _ _ _ _ hx hy) (@twoway_over _ _ _ qi1 _ _ _ _ hy hx))

theorem twoway_leak {w : I → C.Obj} {z : ∀ i, (w i).Flag} {f : ∀ i, v i ⟶ₕ w i}
    (hx : Richly x) (hz : Richly z) (hf : Richly (fun i => (f i).graph)) :
    TwoWay (fun i => (x i).leak (f i) (z i)) := by
  unfold leak
  have hv := petit_ambient hx
  have hw := petit_ambient hz
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q10 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (w (q2 i))) (q6 : Richly q4) (q7 : Richly q5) =>
     have q8 := (@Hom.rich_image _ _ _ qi1 _ _ _ _ (@Petit.pull I _ _ _ v hv q1 q2 q3) (@Petit.pull I _ _ _ w hw q1 q2 q3) q6 _ (Richly.pull hf _ q3) :); (@Sub.twoway_leak _ _ _ qi1 _ _ _ _ (@Petit.pull I _ _ _ w hw q1 q2 q3) q8 q7 :)
   exact @twoway_cross _ _ _ qi1 _ _ _ _ _ qi1 _ _ (fun i x y => Sub.leak (Hom.image (f i) x) y) hx hz q10)

theorem twoway_moment {u : ∀ i, (v i).Sub} (hx : Richly x) (hu : Richly u) :
    TwoWay (fun i => (x i).moment (u i)) := by
  unfold moment
  have := petit_ambient hx
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q8 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : Richly q4) => have q6 := (@Sub.rich_inf _ _ _ qi1 _ _ _ _ (Richly.pull hu _ q3) q5 :);
     (@Sub.twoway_dim _ _ _ qi1 _ _ _ (@Petit.pull I _ _ _ v this q1 q2 q3) q6 :)
   exact @twoway_lift _ _ _ qi1 _ _ _ (fun i b => Sub.dim (u i ⊓ b)) hx q8)

theorem twoway_pair (hx : Richly x) (hy : Richly y) :
    TwoWay (fun i => (x i).pair (y i)) := by unfold pair; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q7 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : Richly q4) =>
                                                             @twoway_moment _ _ _ qi1 _ _ _ _ (Richly.pull hy _ q3) q5
                                                           exact @twoway_lift _ _ _ qi1 _ _ _ (fun i => moment (y i)) hx q7)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
