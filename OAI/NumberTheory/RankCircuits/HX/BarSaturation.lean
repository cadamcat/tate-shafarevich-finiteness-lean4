-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U : X.Sub} {V : Y.Sub} {B m n k : G.R}

namespace Hom

/-- Suffix index identity for a homomorphism: an image sufficiently close
to surjective forces the kernel sufficiently close to zero when source
and target depths agree. -/
theorem suffix_index (f : X ⟶ₕ Y) (t : G.R) :
    f.ker.leak (X.rollIm t) = (Y.rollKer t).leak f.range + X.depth t - Y.depth t := by
  have r := f.dim_ker_add_range
  have s := f.dim_inf_ker_add_image (X.rollIm t)
  rw [image_rollIm,Sub.dim_roll, inf_comm f.range] at s
  rw [Y.depth_ker,depth,Sub.leak,Sub.leak, inf_comm f.ker]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Sub.dim (rollIm X t ⊓ ker f)
   let q3 := Sub.dim (ker f) - q2
   let q4 := Sub.dim (rollKer Y t)
   let q5 := Sub.dim (rollKer Y t ⊓ range f)
   let q6 := Sub.dim (rollIm X t)
   let q7 := q4 - q5 + (dim X - q6) - q4
   have q9 := @Scale.instIsStrictOrderedRingR G
   let q10 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q9 }
   let q11 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R G) q10 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q5) q12
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
   let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q4) q13 (@Cash.Proof.aj (Scale.R G) q10 q14 q15)
   let q17 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q18 := @Cash.Proof.cLeaf (Scale.R G) q10 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q6) q18
   let q20 := Cash.Proof.pre (dim X) 1 Cash.Proof.eps
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 (dim X)) q19 (@Cash.Proof.ajs (Scale.R G) q10 q21 q22)
   let q24 := Cash.Proof.node q15 q21
   have q25 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.node q14 q22) q24
   have q26 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q10 q14 q22) (@Cash.Proof.aj (Scale.R G) q10 q15 q21) q25
   have q27 := @Cash.Proof.cLeaf (Scale.R G) q10 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q4) q27
   have q29 := @Cash.Proof.left0 (Scale.R G) _ q14 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) Cash.Proof.z q22 q27 (@Cash.Proof.azl (Scale.R G) q10 q22)
   have q30 := Cash.Proof.left0 _ _ _ _ _ q29 (@Cash.Proof.aj (Scale.R G) q10 q22 q24)
   have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ q10 _ _ _ _ _ q16 q23 q26) q28 q30
   have q32 := @Cash.Proof.normAtom (Scale.R G) q10 (Sub.dim (ker f))
   let q33 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q34 := @Cash.Proof.cLeaf (Scale.R G) q10 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q2) q34
   let q36 := Cash.Proof.pre (Sub.dim (ker f)) 1 Cash.Proof.eps
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
   have q39 := Cash.Proof.normSub _ _ _ _ _ q32 q35 (@Cash.Proof.ajs (Scale.R G) q10 q37 q38)
   have q40 := @Cash.Proof.cLeaf (Scale.R G) q10 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q41 := @Cash.Proof.cLeaf (Scale.R G) q10 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q43 := Cash.Proof.normSub _ _ _ _ _ q31 (Cash.Proof.normNeg _ _ _ q39 q42) (@Cash.Proof.both _ _ q22 q24 _ _ _ _ _ (@Cash.Proof.aj _ _ q22 _) (@Cash.Proof.ajs _ _ q24 _) (@Cash.Proof.aj _ _ _ _))
   have q44 := fun (q8 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q7) => Cash.Proof.certify _ _ _ _ q43 q8
   have q46 := @Cash.Proof.cLeaf (Scale.R G) q10 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.cLeaf (Scale.R G) q10 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf (Scale.R G) q10 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q46 q49 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q51 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q31 q50) (@Cash.Proof.both _ _ q38 q37 _ _ _ _ _ (@Cash.Proof.ajs _ _ q38 _) (@Cash.Proof.aj _ _ q37 _) (@Cash.Proof.aj _ _ _ _))
   have q52 := fun (q45 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q3) => Cash.Proof.certify _ _ _ _ q51 q45
   let q54 := Cash.Proof.node q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q33)
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   have q56 := @Cash.Proof.normAtom (Scale.R G) q10 (Sub.dim (range f))
   have q57 := Cash.Proof.normAdd _ _ _ _ _ q32 q56 (@Cash.Proof.ajs _ _ q37 _)
   let q58 := Cash.Proof.pre (Sub.dim (range f)) 1 Cash.Proof.eps
   have q59 := @Cash.Proof.cLeaf (Scale.R G) q10 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.both _ _ _ _ _ _ _ q59 q41 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)
   have q61 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.node q55 q21)
   have q62 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q10 q21 q55) q61
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 (dim X)) (Cash.Proof.normNeg _ _ _ q57 q60) q62
   have q64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 r
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q58) rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q36) rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q20) rfl
   have q68 := @Cash.Proof.aj (Scale.R G) q10 q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q69 := @Cash.Proof.aj (Scale.R G) q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.node q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20))
   have q70 := Cash.Proof.mulL _ _ _ _ _ _ q65 (Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q68) q69
   have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q2) (@Cash.Proof.normSub _ _ _ q5 _ q15 _ q56 q13 (@Cash.Proof.aj _ _ _ q15)) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.both _ _ _ _ q38 _ _ _ _ q34 (@Cash.Proof.both _ _ _ q15 _ _ _ _ _ q59 q47 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z))
   have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q10 q6) q71 (@Cash.Proof.right0 _ _ q38 _ _ _ _ (@Cash.Proof.aj _ _ _ q38) (@Cash.Proof.aj _ _ _ _))
   have q73 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q72 s
   have q74 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.left1 _ _ q55 q24 _ q21 _ (@Cash.Proof.left0 _ _ q15 q21 _ _ q21 q47 (@Cash.Proof.azl _ _ q21)) (@Cash.Proof.aj _ _ q55 q21)) q61
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both _ _ q22 _ _ q38 _ _ _ q46 q34 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) q74 (@Cash.Proof.azl _ _ _)
   have q77 := fun (q53 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q54 (Cash.Proof.node q55 q24))) => have q76 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q64 q70)
     (Cash.Proof.hadd _ _ _ _ _ q53 q73 q75) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q59 (@Cash.Proof.both _ _ q37 _ q55 q21 _ _ _ q41 (@Cash.Proof.cLeaf _ _ q20 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) (@Cash.Proof.azl
     (Scale.R G) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q76 :)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q17) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q33) rfl
   have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj _ _ q22 _)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q10 q11) rfl
   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q65 q82 (@Cash.Proof.aj _ _ _ q15)
   have q84 := @Cash.Proof.aj (Scale.R G) q10 q54 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) q15)
   have q85 := Cash.Proof.heqMul _ _ _ q73 (Cash.Proof.mulL _ _ _ _ _ _ q81 q83 q84)
   have q86 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.left1 _ _ q37 _ q15 _ _ (@Cash.Proof.left0 _ _ _ _ q15 _ _ q12 (@Cash.Proof.azl _ _ _)) q68) q69
   have q87 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ q38 q22 _ _ _ _ q18 q40 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) q86 (@Cash.Proof.azl _ _ _)
   have q89 := fun (q78 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) q38) (Cash.Proof.node q37 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q20))))) => have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 (Cash.Proof.hadd _ _ _ _ _ q78 q85 q87) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q58 _ _ rfl) (@Cash.Proof.both _ _ q55 q21 q37 _ _ _ _
     (@Cash.Proof.cLeaf _ _ q36 _ _ rfl) q48 (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q10 Cash.Proof.z)) :); (Cash.Proof.hfalse q88 :)
   have q91 := fun (q1 : ¬q3 = q7) => Or.elim (Or.imp q44 q52 (Cash.Proof.neCases _ _ _ q1)) q77 q89
   exact Classical.byContradiction q91)

variable {c : G.R} {f : X ⟶ₕ Y}

theorem ker_suffix (x : X.Free B k) (y : Y.Free B k) (h : Y.rollIm c ≤ f.range) :
    f.ker ≤ X.rollIm (B-c) := by
  rw [← Sub.leak_eq_zero,suffix_index, ← y.im, Sub.leak_eq_zero.mpr h, x.depth, y.depth]
  ring

theorem proj_rollIm (U : X.Sub) (t : G.R) :
    U.proj.image (X.rollIm t) = U.quo.rollIm t := by
  rw [image_rollIm,U.proj_surjective.range]; rfl

/-- Under a suffix bound, the full preimage of a compatible free target
subbar differs from source subbar only in final suffix. -/
theorem preimage_suffix (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V) :
    f.preimage V ≤ U ⊔ X.rollIm (B-c) := by
  have hq : V.quo.rollIm c ≤ (f.quoMap U V e).range := by
    rw [← proj_rollIm]
    intro s z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨t,rfl⟩ := mem_range.mp (h hw)
    exact mem_range.mpr ⟨_, quoMap_proj f U V e t⟩
  have eq : U.proj.preimage (U.quo.rollIm (B-c)) = U ⊔ X.rollIm (B-c) := by
    rw [← proj_rollIm,preimage_image,U.proj_ker]
  rw [← eq]
  intro s z hz
  rw [mem_preimage] at hz ⊢
  apply ker_suffix (u.quo x) (v.quo y) hq
  rwa [mem_ker,quoMap_proj,V.proj_eq_zero]

/-- Suffix saturation. A map of free bars of the same size and mass-density
fills an end suffix of positive length in target. If it carries one free
subbar into a second of the same size and mass-density, its image there
cannot be any larger than the carried image. -/
theorem saturation (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (cb : c < B) (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V) :
    f.image U = V ⊓ f.range := by
  apply le_antisymm (le_inf e (image_le_range ..))
  apply Sub.le_of_full_roll (B:=B) _ (sub_pos.mpr cb)
  · intro s z hz
    obtain ⟨vz,mz⟩ := Sub.mem_inf.mp hz
    obtain ⟨a,rfl⟩ := mem_range.mp mz
    obtain ⟨b,hb,w,hw,rfl⟩ := Sub.mem_sup.mp (preimage_suffix x y u v h e (mem_preimage.mpr vz))
    rw [apply_add] at vz ⊢
    have vw : f w ∈ₕ V := by
      simpa using V.sub_mem vz (e (f.mem_image_of_mem hb))
    refine Sub.mem_sup.mpr ⟨f w,?_,_,f.mem_image_of_mem hb,add_comm ..⟩
    have g : f w ∈ₕ V.roll (B-c) := by
      rw [← v.inf_rollIm y]; exact Sub.mem_inf.mpr ⟨vw,f.apply_mem_rollIm hw⟩
    obtain ⟨t,vt,et⟩ := Sub.mem_roll.mp g
    refine Sub.mem_roll.mpr ⟨_,Sub.mem_inf.mpr ⟨vt,?_⟩,et⟩
    obtain ⟨r,rfl⟩ := mem_rollIm.mp hw
    have e' : t - f r ∈ₕ Y.rollKer (B-c) := by simp [et]
    rw [← y.im] at e'
    simpa using f.range.add_mem (h e') (f.apply_mem_range r)
  · exact le_trans (Sub.roll_le_rollIm ..) (by rw [y.kill]; exact bot_le)

theorem saturated_preimage (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (cb : c < B) (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V) :
    f.preimage V = f.ker ⊔ U := by
  rw [← preimage_image,saturation x y u v cb h e]
  ext; simp

/-- **Tiling** the projection length through two stages of fee.
The downstream kernel f is controlled down to time c; upstream quotient
kills the final suffix of length c. -/
theorem tiling (x : X.Free B k) (y : Y.Free B k) (u : U.Free B m) (v : V.Free B m)
    (h : Y.rollIm c ≤ f.range) (e : f.image U ≤ V)
    {Q : X.Sub} (q : X.rollIm (B-c) ≤ Q) :
    V.leak (f.image Q) = V.leak f.range + U.leak Q := by
  have eq : f.preimage V ⊔ Q = U ⊔ Q :=
    le_antisymm (sup_le ((preimage_suffix x y u v h e).trans
      (sup_le_sup le_rfl q)) le_sup_right) (sup_le_sup (image_le.mp e) le_rfl)
  rw [← inf_eq_right.mpr (image_le_range f Q), Sub.leak_inf,
    inf_comm, ← image_preimage, leak_image, preimage_image,
    sup_eq_right.mpr ((ker_suffix x y h).trans q)]
  congr 1
  rw [Sub.leak_eq,eq,← Sub.leak_eq]

end Hom
end OAI.NumberTheory.RankCircuits.HX
