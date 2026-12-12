/-
  T330 piece 996. found/Pnp996 -- the conditions of the universal check are decided (route (a)-2,
  route R1: to chain the register stage after Pnp994 the rejecting side needs, for the condition
  of Pnp994, a proof that it holds or a proof that it fails; each part is decided: the format
  condition is equality of s with the log re-encoded from its own decoding, the records at
  places and the transitions are finite conjunctions of decided facts).

  all_dec: a finite conjunction of decided facts is decided. fmtC_dec: FmtC holds iff s equals
  encLog w (decL w s) T, which eqL decides. trAll_dec, valid_dec: Valid lg P w (T + 1) is decided
  through valid_iff. cpc_dec: the condition of full_pc_spec is decided.
    * all_dec, fmtC_dec, trAll_dec, valid_dec, cpc_dec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp994
import found.Pnp969

namespace Found.Pnp996

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog len_encLog)
open Found.Pnp805 (nthS)
open Found.Pnp885 (Valid)
open Found.Pnp957 (decL)
open Found.Pnp961 (InP inP_dec)
open Found.Pnp969 (TrAll valid_iff)
open Found.Pnp973 (FmtC)

theorem all_dec (D : Nat -> Prop) (dec : forall s, D s \/ (D s -> False)) (n : Nat) :
    (forall t, t < n -> D t) \/ ((forall t, t < n -> D t) -> False) := by
  cases Found.Pnp967.all_or_first D dec n with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨t0, ht0, hn, _⟩ := h
    exact Or.inr (fun ha => hn (ha t0 ht0))

theorem fmtC_dec (xs : List (List Bool)) (k w T : Nat) (s : List Bool) (hs : nthS xs k = some s) :
    FmtC xs k w T s \/ (FmtC xs k w T s -> False) := by
  cases e : Found.Pnp17.eqL s (encLog w (decL w s) T) with
  | true =>
    have he : s = encLog w (decL w s) T := Found.Pnp17.eqL_eq _ _ e
    have hk : nthS xs k = some (encLog w (decL w s) T) := by rw [← he]; exact hs
    exact Or.inl ⟨by rw [he]; exact len_encLog w _ T,
      Found.Pnp973.log_recG xs k w (decL w s) T hk (fun u _ => Found.Pnp973.dec_pc_le w _)⟩
  | false =>
    refine Or.inr (fun hc => ?_)
    have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1 hc.2
    have r : Found.Pnp17.eqL s (encLog w (decL w s) T) = true := by
      rw [← he]; exact Found.Pnp17.eqL_refl s
    rw [e] at r
    exact Bool.noConfusion r

theorem trAll_dec (lg : Nat -> Ev) (P : List IIns) (T : Nat) : TrAll lg P T \/ (TrAll lg P T -> False) :=
  all_dec _ (fun t => match Nat.decEq (lg (t + 1)).pc (nextPc (lg t).pc (lg t).out (inthI P (lg t).pc)) with
    | isTrue e => Or.inl e
    | isFalse n => Or.inr n) T

theorem valid_dec (lg : Nat -> Ev) (P : List IIns) (w T : Nat) :
    Valid lg P w (T + 1) \/ (Valid lg P w (T + 1) -> False) := by
  cases all_dec (fun t => InP lg P w t) (inP_dec lg P w) (T + 1) with
  | inr n => exact Or.inr (fun hv => n ((valid_iff lg P w T).1 hv).1)
  | inl a =>
    cases trAll_dec lg P T with
    | inr n => exact Or.inr (fun hv => n ((valid_iff lg P w T).1 hv).2)
    | inl t => exact Or.inl ((valid_iff lg P w T).2 ⟨a, t⟩)

theorem cpc_dec (xs : List (List Bool)) (k w T' H : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) :
    (((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
      ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) \/
    ((((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
      ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) -> False) := by
  cases fmtC_dec xs k w (T' + 1) s hs with
  | inr n => exact Or.inr (fun c => n c.1.1.1)
  | inl f =>
    cases all_dec (fun u => InP (decL w s) P w u) (inP_dec (decL w s) P w) (T' + 1) with
    | inr n => exact Or.inr (fun c => n c.1.1.2)
    | inl a =>
      cases Nat.decEq (decL w s T').pc H with
      | isFalse n => exact Or.inr (fun c => n c.1.2)
      | isTrue eH =>
        cases Nat.decEq (decL w s 0).pc 0 with
        | isFalse n => exact Or.inr (fun c => n c.2.1)
        | isTrue e0 =>
          cases valid_dec (decL w s) P w T' with
          | inr n => exact Or.inr (fun c => n c.2.2)
          | inl v => exact Or.inl ⟨⟨⟨f, a⟩, eH⟩, e0, v⟩

end Found.Pnp996

#print axioms Found.Pnp996.all_dec
#print axioms Found.Pnp996.fmtC_dec
#print axioms Found.Pnp996.trAll_dec
#print axioms Found.Pnp996.valid_dec
#print axioms Found.Pnp996.cpc_dec
