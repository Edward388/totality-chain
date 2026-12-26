/-
  T330 piece 3182. found/Pnp3182 -- chain 3, step C3-7 s4 (TLA9f-16z3, route R2): the value bound of polynomial
  multiplication. The fold of mulLT keeps the state (mulLN q tl b, (b, q+1)) (mul_run); its entries are below q+1
  (red_mulLN, red_allB) and its length is at most |tl| + |b| (len_mulLN, from len_addLN and len_scalN). Each step
  satisfies the value bound (vb_stepM, Pnp3181), so mulLT a b p does when den p = q + 1, the entries of a and b are at
  most q, |a| + |b| + 1 <= N, q q <= M, q + q <= M, q + 1 < M and W covers the code bounds (vb_mulLT).
    * red_allB, len_scalN, len_addLN, len_mulLN, acc_mul, vb_mulLT.
  CIC dependence: none.
-/
import found.Pnp3181
namespace Found.Pnp3182
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3132 (addLN scalN mulLN)
open Found.Pnp3134 (SM stepM mulLT mul_run den_mulLT Red red_mulLN)
open Found.Pnp3159 (le3)
open Found.Pnp3161 (prodLN)
open Found.Pnp3171 (cS codeSR)
open Found.Pnp3179 (cPP)
open Found.Pnp3181 (vb_stepM)

theorem red_allB (q : Nat) : forall l : List Nat, Red (q + 1) l -> allB q l
  | [], _ => True.intro
  | _ :: l, h => ⟨Nat.le_of_lt_succ h.1, red_allB q l h.2⟩

theorem len_scalN (q c : Nat) : forall l : List Nat, (scalN q c l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_scalN q c l)

theorem len_addLN (q : Nat) : forall (n : Nat) (a b : List Nat), a.length <= n -> b.length <= n -> (addLN q a b).length <= n
  | _, [], _, _, hb => hb
  | _, _ :: _, [], ha, _ => ha
  | 0, _ :: _, _ :: _, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | n + 1, _ :: a, _ :: b, ha, hb => Nat.succ_le_succ (len_addLN q n a b (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem len_mulLN (q : Nat) (b : List Nat) : forall a : List Nat, (mulLN q a b).length <= a.length + b.length
  | [] => Nat.zero_le _
  | x :: a => by
    show (addLN q (scalN q x b) (LibMod.md (q + 1) 0 :: mulLN q a b)).length <= (a.length + 1) + b.length
    have e : (a.length + 1) + b.length = Nat.succ (a.length + b.length) := Nat.succ_add a.length b.length
    rw [e]
    exact len_addLN q _ _ _ (Nat.le_trans (Nat.le_of_eq (len_scalN q x b)) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)))
      (Nat.succ_le_succ (len_mulLN q b a))

section
variable {G : List Ty}

theorem acc_mul (b : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (q : Nat) (hp : den p r = q + 1) (tl : List Nat) :
    lrec (den (G := G) (.pair .nil (.pair b p)) r) (fun a tl acc => den (G := SM :: .nat :: .list .nat :: G) stepM
      (Env.cons acc (Env.cons a (Env.cons tl r)))) tl = ((mulLN q tl (den b r), (den b r, q + 1)) : Ty.D SM) := by
  show lrec ((([] : List Nat), (den b r, den p r)) : Ty.D SM) _ tl = _
  rw [hp]
  exact mul_run r q (den b r) tl

/-- **the value bound of polynomial multiplication.** -/
theorem vb_mulLT (q M N W : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hPP : cPP M N <= W) (hS : cS M N <= W)
    (hqq : Nat.mul q q <= M) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (a b : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (ha : VB W a r) (hb : VB W b r) (hpv : VB W p r)
    (hp : den p r = q + 1) (haB : allB q (den a r)) (hbB : allB q (den b r))
    (hN : (den a r).length + (den b r).length + 1 <= N) :
    VB W (mulLT a b p) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hqM : q <= M := Nat.le_trans (Nat.le_add_right q q) hq2
  have hP1M : q + 1 <= M := Nat.le_of_lt hq1
  have hL : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hcl : forall u : List Nat, allB M u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u hu hn) hL
  have hbN : (den b r).length <= N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) hN)
  have hst : forall tl : List Nat, tl.length <= (den a r).length ->
      (cV (vc SM ((mulLN q tl (den b r), (den b r, q + 1)) : Ty.D SM))).length <= W := fun tl htl =>
    Nat.le_trans (codeSR M N _ _ (q + 1) (allB_mono q M hqM _ (red_allB q _ (red_mulLN q (den b r) tl)))
      (Nat.le_trans (len_mulLN q (den b r) tl) (Nat.le_trans (Nat.add_le_add_right htl _) (Nat.le_trans (Nat.le_succ _) hN)))
      (allB_mono q M hqM _ hbB) hbN hP1M) hS
  have eF : den (G := G) (.listrec a (.pair .nil (.pair b p)) stepM) r = ((mulLN q (den a r) (den b r), (den b r, q + 1)) : Ty.D SM) :=
    acc_mul b p r q hp (den a r)
  have hpr : (cV (vc (.prod (.list .nat) .nat) ((den b r, den p r) : Ty.D (.prod (.list .nat) .nat)))).length <= W :=
    Nat.le_trans (Eq.mpr (congrArg (fun x : Nat => (cV (vc (.prod (.list .nat) .nat) ((den b r, x) : Ty.D (.prod (.list .nat) .nat)))).length
      <= cL M N + cL M N + 2 + (6 * M + 2)) hp) (prodLN M N (den b r) (q + 1) (allB_mono q M hqM _ hbB) hbN hP1M)) hW
  have hs0 : (cV (vc SM (den (G := G) (.pair .nil (.pair b p)) r))).length <= W := by
    show (cV (vc SM ((([] : List Nat), (den b r, den p r)) : Ty.D SM))).length <= W
    rw [hp]
    exact hst [] (Nat.zero_le _)
  have vL : VB W (G := G) (.listrec a (.pair .nil (.pair b p)) stepM) r := by
    refine ⟨?_, ha, ⟨hs0, hcl [] True.intro (Nat.zero_le N), ⟨hpr, hb, hpv⟩⟩, ?_⟩
    · rw [eF]; exact hst _ (Nat.le_refl _)
    · refine rec_inv _ (fun u => allB q u /\ u.length <= (den a r).length) (fun x tl hq => ?_)
        (fun _ _ hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) (den a r) ⟨haB, Nat.le_refl _⟩
      refine Eq.mpr (congrArg (fun s : Ty.D SM => VB W stepM (Env.cons (t := SM) s (Env.cons (t := .nat) x
        (Env.cons (t := .list .nat) tl r)))) (acc_mul b p r q hp tl)) ?_
      have htl : tl.length + 1 <= (den a r).length := hq.2
      exact vb_stepM q M N W h8 h3 hW hPP hS hqq hq2 hq1 r x tl _ (den b r) hq.1.1
        (red_allB q _ (red_mulLN q (den b r) tl))
        (Nat.le_trans (Nat.succ_le_succ (len_mulLN q (den b r) tl))
          (Nat.le_trans (Nat.le_of_eq (Nat.succ_add tl.length (den b r).length).symm)
            (Nat.le_trans (Nat.add_le_add_right htl _) (Nat.le_trans (Nat.le_succ _) hN))))
        hbB hbN
  refine ⟨?_, vL⟩
  refine Eq.mpr (congrArg (fun l : List Nat => (cV (vc (.list .nat) l)).length <= W) (den_mulLT q a b p r hp)) ?_
  exact hcl _ (allB_mono q M hqM _ (red_allB q _ (red_mulLN q (den b r) (den a r))))
    (Nat.le_trans (len_mulLN q (den b r) (den a r)) (Nat.le_trans (Nat.le_succ _) hN))

end

end Found.Pnp3182

#print axioms Found.Pnp3182.red_allB
#print axioms Found.Pnp3182.len_scalN
#print axioms Found.Pnp3182.len_addLN
#print axioms Found.Pnp3182.len_mulLN
#print axioms Found.Pnp3182.acc_mul
#print axioms Found.Pnp3182.vb_mulLT
