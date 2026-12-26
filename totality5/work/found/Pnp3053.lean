/-
  T330 piece 3053. found/Pnp3053 -- chain 3, step C3-7 s4 (TLA9f-1, route R2): the remainder mod p as a TL term, the
  first arithmetic piece of the uniform field F_p[x]/(g). A counter c runs from 0 and wraps to 0 when it reaches p
  (mstep); after a steps, a = p q + c with c < p (cnt_inv), so the counter is md p a (cnt_md). modT carries p in its
  state like mulT of Pnp3048 (den_modT).
    * mstep, cnt, e1, e2, cnt_inv, cnt_md, modT, den_modT.
  CIC dependence: none.
-/
import found.Pnp3048
namespace Found.Pnp3053
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bltT den_blt)
open LibMod (md md_unique)

/-- one counter step mod p. -/
def mstep (p c : Nat) : Nat := cond (Nat.blt (c + 1) p) (c + 1) 0

def cnt (p : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => mstep p (cnt p k)

theorem e1 (p q c : Nat) (k : Nat) (h : k = p * q + c) : k + 1 = p * q + (c + 1) := by rw [h]; lib_nat
theorem e2 (p q c : Nat) (k : Nat) (h : k = p * q + c) (hc : c + 1 = p) : k + 1 = p * (q + 1) + 0 := by
  rw [h, (hc.symm : p = c + 1)]; lib_nat

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem cnt_inv (p : Nat) (hp : 0 < p) : forall k, cnt p k < p /\ Exists (fun q => k = p * q + cnt p k)
  | 0 => ⟨hp, ⟨0, by show 0 = p * 0 + 0; lib_nat⟩⟩
  | k + 1 => by
    obtain ⟨hlt, q, hq⟩ := cnt_inv p hp k
    show mstep p (cnt p k) < p /\ Exists (fun q' => k + 1 = p * q' + mstep p (cnt p k))
    unfold mstep
    generalize hb : Nat.blt (cnt p k + 1) p = b
    cases b with
    | true => exact ⟨lt_of_blt hb, q, e1 p q _ k hq⟩
    | false =>
      have hge : p <= cnt p k + 1 := Nat.ge_of_not_lt (fun h => Bool.noConfusion (hb.symm.trans (Nat.ble_eq_true_of_le h)))
      exact ⟨hp, q + 1, e2 p q _ k hq (Nat.le_antisymm hlt hge)⟩

theorem cnt_md (p : Nat) (hp : 0 < p) (k : Nat) : cnt p k = md p k :=
  match cnt_inv p hp k with
  | ⟨hlt, _, hq⟩ => (md_unique hlt hq).1.symm

section
variable {G : List Ty}

/-- the remainder of a by p. -/
def modT (a p : Tm G .nat) : Tm G .nat :=
  .fst (.natrec a (.pair .zero p)
    (.pair (.ite (bltT (.succ (.fst (.var .z))) (.snd (.var .z))) (.succ (.fst (.var .z))) .zero) (.snd (.var .z))))

theorem nrec_cnt (p : Nat) : forall k, nrec ((0 : Nat), p) (fun _ s => (mstep s.2 s.1, s.2)) k = (cnt p k, p)
  | 0 => rfl
  | k + 1 => by
    show (mstep (nrec ((0 : Nat), p) (fun _ s => (mstep s.2 s.1, s.2)) k).2
        (nrec ((0 : Nat), p) (fun _ s => (mstep s.2 s.1, s.2)) k).1, (nrec ((0 : Nat), p) (fun _ s => (mstep s.2 s.1, s.2)) k).2) = _
    rw [nrec_cnt p k]
    rfl

theorem step_eq (i : Nat) (s : Nat × Nat) (r : Env G) :
    den (G := Ty.prod .nat .nat :: .nat :: G)
      (.pair (.ite (bltT (.succ (.fst (.var .z))) (.snd (.var .z))) (.succ (.fst (.var .z))) .zero) (.snd (.var .z)))
      (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r)) = (mstep s.2 s.1, s.2) := by
  show (cond (den (G := Ty.prod .nat .nat :: .nat :: G) (bltT (.succ (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod .nat .nat) s (.cons (t := .nat) i r))) (s.1 + 1) 0, s.2) = _
  rw [den_blt]
  rfl

/-- **mod p by a TL term.** -/
theorem den_modT (a p : Tm G .nat) (r : Env G) (hp : Nat.lt 0 (den p r)) : den (modT a p) r = md (den p r) (den a r) :=
  (congrArg Prod.fst ((Found.Pnp2987.nrec_congr (A := Nat × Nat) ((0 : Nat), den p r) _
    (fun _ s => (mstep s.2 s.1, s.2)) (fun i s => step_eq i s r) (den a r)).trans (nrec_cnt (den p r) (den a r)))).trans
    (cnt_md (den p r) hp (den a r))

end

end Found.Pnp3053

#print axioms Found.Pnp3053.e1
#print axioms Found.Pnp3053.e2
#print axioms Found.Pnp3053.lt_of_blt
#print axioms Found.Pnp3053.cnt_inv
#print axioms Found.Pnp3053.cnt_md
#print axioms Found.Pnp3053.nrec_cnt
#print axioms Found.Pnp3053.step_eq
#print axioms Found.Pnp3053.den_modT
