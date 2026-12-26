/-
  T330 piece 3159. found/Pnp3159 -- chain 3, step C3-7 s4 (TLA9f-16q, route R2): the value bound of the mod-p term.
  A pair of numbers at most M codes in at most 3(6M+2)+2 bits (pairN). The counter step of modT keeps its state
  (c, p) with c < p (mstep_le), so when 0 < p < M and 3(6M+2)+2 <= V, every value met by modT codes
  in at most V bits (vb_modT).
    * e3, pairN, le3, mstep_le, st_modT, step_vb, vb_modT.
  CIC dependence: none.
-/
import found.Pnp3053
import found.Pnp3002
namespace Found.Pnp3159
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb bb vb_blt)
open Found.Pnp3053 (modT mstep cnt cnt_inv nrec_cnt step_eq)

theorem e3 (A : Nat) : A + A + 2 + A = 3 * A + 2 := by lib_nat

/-- a pair of numbers at most M codes in at most 3(6M+2)+2 bits. -/
theorem pairN (M V : Nat) (h : 3 * (6 * M + 2) + 2 <= V) (x y : Nat) (hx : x <= M) (hy : y <= M) :
    (cV (vc (.prod .nat .nat) ((x, y) : Ty.D (.prod .nat .nat)))).length <= V := by
  show (enc (cV (vcN x)) (cV (vcN y))).length <= V
  rw [enc_len]
  have hx' := cvN_le x M hx
  have hy' := cvN_le y M hy
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx' hx') (Nat.le_refl 2)) hy')
    (Nat.le_trans (Nat.le_of_eq (e3 (6 * M + 2))) h)

theorem le3 (A V : Nat) (h : 3 * A + 2 <= V) : A <= V :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right A A) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ A)))
    (Nat.le_trans (Nat.le_of_eq (e3 A)) h)

theorem mstep_le (p c : Nat) (h : c < p) : mstep p c <= p := by
  show cond (Nat.blt (c + 1) p) (c + 1) 0 <= p
  cases Nat.blt (c + 1) p with
  | true => exact h
  | false => exact Nat.zero_le p

section
variable {G : List Ty}

/-- the state of the modT counter. -/
theorem st_modT (p : Tm G .nat) (r : Env G) (j : Nat) :
    nrec (den (G := G) (.pair .zero p) r) (fun i acc => den (G := Ty.prod .nat .nat :: .nat :: G)
      (.pair (.ite (bltT (.succ (.fst (.var .z))) (.snd (.var .z))) (.succ (.fst (.var .z))) .zero) (.snd (.var .z)))
      (.cons (t := .prod .nat .nat) acc (.cons (t := .nat) i r))) j = (cnt (den p r) j, den p r) :=
  (Found.Pnp2987.nrec_congr (A := Nat × Nat) ((0 : Nat), den p r) _
    (fun _ s => (mstep s.2 s.1, s.2)) (fun i s => step_eq i s r) j).trans (nrec_cnt (den p r) j)

theorem step_vb (M V : Nat) (h8 : 8 <= V) (h : 3 * (6 * M + 2) + 2 <= V) (r : Env G) (c P j : Nat) (hc : c < P)
    (hP1 : Nat.lt P M) :
    VB V (G := Ty.prod .nat .nat :: .nat :: G)
      (.pair (.ite (bltT (.succ (.fst (.var .z))) (.snd (.var .z))) (.succ (.fst (.var .z))) .zero) (.snd (.var .z)))
      (.cons (t := .prod .nat .nat) ((c, P) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h
  have hP : P <= M := Nat.le_of_lt hP1
  have hv : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.var .z)
      (.cons (t := .prod .nat .nat) ((c, P) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) :=
    pairN M V h c P (Nat.le_trans (Nat.le_of_lt hc) hP) hP
  have hc1 : Nat.le (Nat.succ c) M := Nat.le_trans hc hP
  have hfst : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.fst (.var .z))
      (.cons (t := .prod .nat .nat) ((c, P) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) :=
    ⟨nb M V hM c (Nat.le_trans (Nat.le_of_lt hc) hP), hv⟩
  have hsnd : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.snd (.var .z))
      (.cons (t := .prod .nat .nat) ((c, P) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) :=
    ⟨nb M V hM P hP, hv⟩
  have hsucc : VB V (G := Ty.prod .nat .nat :: .nat :: G) (.succ (.fst (.var .z)))
      (.cons (t := .prod .nat .nat) ((c, P) : Ty.D (.prod .nat .nat)) (.cons (t := .nat) j r)) :=
    ⟨nb M V hM (Nat.succ c) hc1, hfst⟩
  have hm : mstep P c <= M := Nat.le_trans (mstep_le P c hc) hP
  have hval := step_eq (G := G) j ((c, P) : Nat × Nat) r
  refine ⟨?_, ⟨?_, vb_blt M V h8 hM _ _ _ hsucc hsnd ?_, hsucc, nb M V hM 0 (Nat.zero_le M)⟩, hsnd⟩
  · exact Eq.mpr (congrArg (fun s : Nat × Nat => (cV (vc (.prod .nat .nat) s)).length <= V) hval) (pairN M V h _ _ hm hP)
  · exact Eq.mpr (congrArg (fun s : Nat × Nat => (cV (vcN s.1)).length <= V) hval) (nb M V hM _ hm)
  · exact Nat.le_trans (Nat.succ_le_succ hc) hP1

/-- **the value bound of the mod-p term.** -/
theorem vb_modT (M V : Nat) (h8 : 8 <= V) (h : 3 * (6 * M + 2) + 2 <= V) (a p : Tm G .nat) (r : Env G)
    (ha : VB V a r) (hp : VB V p r) (hp0 : Nat.lt 0 (den p r)) (hpM1 : Nat.lt (den p r) M) :
    VB V (modT a p) r := by
  have hM : 6 * M + 2 <= V := le3 (6 * M + 2) V h
  have hpM : Nat.le (den p r) M := Nat.le_of_lt hpM1
  have hst := st_modT p r (den a r)
  have hlt := (cnt_inv (den p r) hp0 (den a r)).1
  refine ⟨?_, ⟨?_, ha, ⟨pairN M V h 0 _ (Nat.zero_le M) hpM, nb M V hM 0 (Nat.zero_le M), hp⟩, fun j hj => ?_⟩⟩
  · exact Eq.mpr (congrArg (fun s : Nat × Nat => (cV (vcN s.1)).length <= V) hst)
      (nb M V hM _ (Nat.le_trans (Nat.le_of_lt hlt) hpM))
  · exact Eq.mpr (congrArg (fun s : Nat × Nat => (cV (vc (.prod .nat .nat) s)).length <= V) hst)
      (pairN M V h _ _ (Nat.le_trans (Nat.le_of_lt hlt) hpM) hpM)
  · have hj' := st_modT p r j
    rw [hj']
    exact step_vb M V h8 h r _ _ j (cnt_inv (den p r) hp0 j).1 hpM1

end

end Found.Pnp3159

#print axioms Found.Pnp3159.e3
#print axioms Found.Pnp3159.pairN
#print axioms Found.Pnp3159.le3
#print axioms Found.Pnp3159.mstep_le
#print axioms Found.Pnp3159.st_modT
#print axioms Found.Pnp3159.step_vb
#print axioms Found.Pnp3159.vb_modT
