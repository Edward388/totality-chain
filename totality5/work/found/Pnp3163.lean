/-
  T330 piece 3163. found/Pnp3163 -- chain 3, step C3-7 s4 (TLA9f-16s, route R2): the value bounds of the product and
  the scalar multiple. The repeated addition of mulT keeps the state (a j, a) (st_mulT), so when a <= M, a b <= M and
  3(6M+2)+2 <= V every value met by mulT codes in at most V bits (vb_mulT). The fold of scalT keeps the state
  (mulL c tl, c) (st_scalT); when c <= M, every entry x of the list is at most M with x c <= M, the list has at most N
  entries, and 2 cL M N + 2 + (6M+2) <= V, every value met by scalT codes in at most V bits (vb_scalT).
    * st_mulT, stepVB_mul, vb_mulT, allB_mulL, st_scalT, stepVB_S, vb_scalT.
  CIC dependence: none.
-/
import found.Pnp3161
import found.Pnp3057
import found.Pnp3048
namespace Found.Pnp3163
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb vb_add)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3048 (mulT nrec_mul den_mulT)
open Found.Pnp3055 (lrec_congr GL)
open Found.Pnp3057 (scalT mulL len_mulL lrec_mulL)
open Found.Pnp3159 (le3 pairN)
open Found.Pnp3161 (prodLN)

section
variable {G : List Ty}

theorem st_mulT (a : Tm G .nat) (r : Env G) (j : Nat) :
    nrec (den (G := G) (.pair .zero a) r) (fun i s => den (G := Ty.prod .nat .nat :: .nat :: G)
      (.pair (addT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r))) j =
      ((Nat.mul (den a r) j, den a r) : Nat × Nat) :=
  (Found.Pnp2987.nrec_congr (A := Nat × Nat) ((0 : Nat), den a r)
    (fun i s => den (G := Ty.prod .nat .nat :: .nat :: G)
      (.pair (addT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r)))
    (fun _ s => (Nat.add s.1 s.2, s.2))
    (fun i s => congrArg (fun x : Nat => (x, s.2)) (den_add (G := Ty.prod .nat .nat :: .nat :: G) (.fst (.var .z)) (.snd (.var .z))
      (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r)))) j).trans (nrec_mul (den a r) j)

theorem stepVB_mul (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (r : Env G) (A j b : Nat) (hj : j < b) (hA : A <= M)
    (hab : A * b <= M) :
    VB V (G := Ty.prod .nat .nat :: .nat :: G) (.pair (addT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod .nat .nat) ((A * j, A) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hj1 : A * (j + 1) <= M := Nat.le_trans (Nat.mul_le_mul_left A hj) hab
  have hAj : A * j <= M := Nat.le_trans (Nat.mul_le_mul_left A (Nat.le_succ j)) hj1
  have hv : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.var .z)
      (.cons (t := .prod .nat .nat) ((A * j, A) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) := pairN M V h3 _ _ hAj hA
  have hsnd : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.snd (.var .z))
      (.cons (t := .prod .nat .nat) ((A * j, A) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) := ⟨nb M V hM A hA, hv⟩
  have hfst : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.fst (.var .z))
      (.cons (t := .prod .nat .nat) ((A * j, A) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) := ⟨nb M V hM _ hAj, hv⟩
  have e := den_add (G := Ty.prod .nat .nat :: .nat :: G) (.fst (.var .z)) (.snd (.var .z))
    (.cons (t := .prod .nat .nat) ((A * j, A) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r))
  refine ⟨?_, vb_add M V hM _ _ _ hfst hsnd hj1, hsnd⟩
  exact Eq.mpr (congrArg (fun x : Nat => (cV (vc (.prod .nat .nat) ((x, A) : Ty.D (.prod .nat .nat)))).length <= V) e)
    (pairN M V h3 _ _ hj1 hA)

/-- **the value bound of the product.** -/
theorem vb_mulT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r) (hb : VB V b r)
    (haM : Nat.le (den a r) M) (hab : Nat.le (Nat.mul (den a r) (den b r)) M) : VB V (mulT a b) r := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hst := st_mulT a r (den b r)
  refine ⟨?_, ⟨?_, hb, ⟨pairN M V h3 0 _ (Nat.zero_le M) haM, nb M V hM 0 (Nat.zero_le M), ha⟩, fun j hj => ?_⟩⟩
  · exact Eq.mpr (congrArg (fun s : Nat × Nat => (cV (vcN s.1)).length <= V) hst) (nb M V hM _ hab)
  · exact Eq.mpr (congrArg (fun s : Nat × Nat => (cV (vc (.prod .nat .nat) s)).length <= V) hst) (pairN M V h3 _ _ hab haM)
  · rw [st_mulT a r j]
    exact stepVB_mul M V h3 r _ j _ hj haM hab

theorem allB_mulL (M c : Nat) : forall l : List Nat, (forall x, List.Mem x l -> Nat.mul x c <= M) -> allB M (mulL c l)
  | [], _ => True.intro
  | x :: l, h => ⟨h x (.head _), allB_mulL M c l (fun y hy => h y (.tail _ hy))⟩

theorem st_scalT (c : Tm G .nat) (r : Env G) (tl : List Nat) :
    lrec (den (G := G) (.pair .nil c) r) (fun a tl acc => den (G := GL G)
      (.pair (.cons (mulT (G := GL G) (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod (.list .nat) .nat) acc (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))) tl = (mulL (den c r) tl, den c r) :=
  (lrec_congr (A := List Nat × Nat) (B := Nat) ((([] : List Nat), den c r)) _
    (fun a _ s => (Nat.mul a s.2 :: s.1, s.2))
    (fun a tl s => congrArg (fun x : Nat => (x :: s.1, s.2))
      (den_mulT (G := GL G) (.var (.s .z)) (.snd (.var .z))
        (.cons (t := .prod (.list .nat) .nat) s (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))))
    tl).trans (lrec_mulL (den c r) tl)

theorem stepVB_S (M N V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (r : Env G) (A : List Nat) (C x : Nat) (tl : List Nat)
    (hA : allB M A) (hAl : A.length + 1 <= N) (hx : x <= M) (hC : C <= M) (hxc : Nat.mul x C <= M) :
    VB V (G := GL G) (.pair (.cons (mulT (G := GL G) (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod (.list .nat) .nat) ((A, C) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h3
  have hAn : A.length <= N := Nat.le_trans (Nat.le_succ _) hAl
  have hcl : allB M (Nat.mul x C :: A) := ⟨hxc, hA⟩
  have hL : forall l : List Nat, allB M l -> l.length <= N -> (cV (vcL (vc .nat) l)).length <= V := fun l hl hn =>
    Nat.le_trans (codeL M N l hl hn) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hW)))
  have hv : VB V (G := GL G) (.var .z)
      (.cons (t := .prod (.list .nat) .nat) ((A, C) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) :=
    Nat.le_trans (prodLN M N A C hA hAn hC) hW
  have hsnd : VB V (G := GL G) (.snd (.var .z))
      (.cons (t := .prod (.list .nat) .nat) ((A, C) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r))) :=
    ⟨nb M V hM C hC, hv⟩
  have hmul := vb_mulT M V h3 (G := GL G) (.var (.s .z)) (.snd (.var .z))
    (.cons (t := .prod (.list .nat) .nat) ((A, C) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r)))
    (nb M V hM x hx) hsnd hx hxc
  have e := den_mulT (G := GL G) (.var (.s .z)) (.snd (.var .z))
    (.cons (t := .prod (.list .nat) .nat) ((A, C) : Ty.D (.prod (.list .nat) .nat)) (.cons (t := .nat) x (.cons (t := .list .nat) tl r)))
  refine ⟨?_, ⟨?_, hmul, ⟨hL A hA hAn, hv⟩⟩, hsnd⟩
  · exact Eq.mpr (congrArg (fun c : Nat => (cV (vc (.prod (.list .nat) .nat) ((c :: A, C) : Ty.D (.prod (.list .nat) .nat)))).length <= V) e)
      (Nat.le_trans (prodLN M N _ C hcl hAl hC) hW)
  · exact Eq.mpr (congrArg (fun c : Nat => (cV (vcL (vc .nat) (c :: A))).length <= V) e) (hL _ hcl hAl)

/-- **the value bound of the scalar multiple.** -/
theorem vb_scalT (M N V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (l : Tm G (.list .nat)) (c : Tm G .nat) (r : Env G)
    (hl : VB V l r) (hc : VB V c r) (hC : Nat.le (den c r) M)
    (hlB : allB M (den l r)) (hxc : forall x, List.Mem x (den l r) -> Nat.mul x (den c r) <= M) (hlN : (den l r).length <= N) :
    VB V (scalT l c) r := by
  have hst := st_scalT c r (den l r)
  have hB := allB_mulL M (den c r) (den l r) hxc
  have hN : (mulL (den c r) (den l r)).length <= N := Nat.le_trans (Nat.le_of_eq (len_mulL _ _)) hlN
  have hW' : forall X, X <= cL M N -> X <= V := fun X hX =>
    Nat.le_trans hX (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hW)))
  refine ⟨?_, ⟨?_, hl, ⟨Nat.le_trans (prodLN M N [] _ True.intro (Nat.zero_le N) hC) hW,
    hW' _ (codeL M N [] True.intro (Nat.zero_le N)), hc⟩, ?_⟩⟩
  · exact Eq.mpr (congrArg (fun s : List Nat × Nat => (cV (vcL (vc .nat) s.1)).length <= V) hst) (hW' _ (codeL M N _ hB hN))
  · exact Eq.mpr (congrArg (fun s : List Nat × Nat => (cV (vc (.prod (.list .nat) .nat) s)).length <= V) hst)
      (Nat.le_trans (prodLN M N _ _ hB hN hC) hW)
  · refine rec_inv _ (fun u => (allB M u /\ (forall x, List.Mem x u -> Nat.mul x (den c r) <= M)) /\ u.length <= N)
      (fun x tl hq => ?_)
      (fun x _ hq => ⟨⟨hq.1.1.2, fun y hy => hq.1.2 y (.tail x hy)⟩, Nat.le_trans (Nat.le_succ _) hq.2⟩)
      (den l r) ⟨⟨hlB, hxc⟩, hlN⟩
    rw [st_scalT c r tl]
    exact stepVB_S M N V h3 hW r _ _ x tl (allB_mulL M _ tl (fun y hy => hq.1.2 y (.tail x hy)))
      (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ (len_mulL _ tl))) hq.2) hq.1.1.1 hC (hq.1.2 x (.head _))

end

end Found.Pnp3163

#print axioms Found.Pnp3163.st_mulT
#print axioms Found.Pnp3163.stepVB_mul
#print axioms Found.Pnp3163.vb_mulT
#print axioms Found.Pnp3163.allB_mulL
#print axioms Found.Pnp3163.st_scalT
#print axioms Found.Pnp3163.stepVB_S
#print axioms Found.Pnp3163.vb_scalT
