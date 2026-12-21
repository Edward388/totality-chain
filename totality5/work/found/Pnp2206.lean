/-
  T330 piece 2206. found/Pnp2206 -- the hierarchy contradiction for the or of two verifiers
  (4th cell, attack (ra): on each chain input one of two sound verifiers is complete).

  orV V1 V2 reads the witness's first bit: true :: w is checked by V1, false :: w by V2, the empty
  witness is rejected (orV_t, orV_f, orV_nil). If both verifiers are sound (accepting means yes)
  and on a yes input one of them accepts a witness one bit shorter than the bound, then orV decides
  the input with the bound (or_iff). So when a program decides orV V1 V2 within time A and this holds on
  the finitely many chain inputs zc (encP V) n, n <= 2^K, the time hierarchy (Pnp2201.hier_fin) is
  contradicted (hier_or). Neither verifier has to be complete on every input: completeness is asked
  input by input, from either side.
    * orV_t, orV_f, orV_nil, or_iff, hier_or.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2201
import found.Pnp2181

namespace Found.Pnp2206

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM)
open Found.Pnp238 (encP)
open Found.Pnp266 (zc)
open Found.Pnp267 (Kc)
open Found.Pnp268 (Ld)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)

/-- Choose the verifier by the witness's first bit; the empty witness is rejected. -/
def pick (V1 V2 : List Bool -> Bool) (x : List Bool) : List Bool -> Bool
  | [] => false
  | true :: w => V1 (enc x w)
  | false :: w => V2 (enc x w)

/-- The or-verifier on an encoded pair. -/
def orV (V1 V2 : List Bool -> Bool) (z : List Bool) : Bool := pick V1 V2 (fET z) (sET z)

theorem orV_t (V1 V2 : List Bool -> Bool) (x w : List Bool) :
    orV V1 V2 (enc x (true :: w)) = V1 (enc x w) := by
  unfold orV
  rw [fET_enc, sET_enc]
  rfl

theorem orV_f (V1 V2 : List Bool -> Bool) (x w : List Bool) :
    orV V1 V2 (enc x (false :: w)) = V2 (enc x w) := by
  unfold orV
  rw [fET_enc, sET_enc]
  rfl

theorem orV_nil (V1 V2 : List Bool -> Bool) (x : List Bool) :
    orV V1 V2 (enc x []) = false := by
  unfold orV
  rw [fET_enc, sET_enc]
  rfl

/-- Two sound verifiers, one of which is complete with a witness one bit shorter than b, give
an or-verifier that decides P with witness bound b. -/
theorem or_iff (V1 V2 : List Bool -> Bool) (P : Prop) (x : List Bool) (b : Nat)
    (S1 : forall w, V1 (enc x w) = true -> P)
    (S2 : forall w, V2 (enc x w) = true -> P)
    (C : P -> Or (Exists fun w : List Bool => w.length + 1 <= b /\ V1 (enc x w) = true)
                 (Exists fun w : List Bool => w.length + 1 <= b /\ V2 (enc x w) = true)) :
    P <-> Exists fun w : List Bool => w.length <= b /\ orV V1 V2 (enc x w) = true :=
  Iff.intro
    (fun h => match C h with
      | Or.inl (Exists.intro w hw) =>
          Exists.intro (true :: w) (And.intro hw.1 (by rw [orV_t]; exact hw.2))
      | Or.inr (Exists.intro w hw) =>
          Exists.intro (false :: w) (And.intro hw.1 (by rw [orV_f]; exact hw.2)))
    (fun h => match h with
      | Exists.intro w hw =>
        match w, hw with
        | [], hw' => by
            have h0 := hw'.2
            rw [orV_nil] at h0
            exact Bool.noConfusion h0
        | true :: w', hw' => S1 w' (by
            have h1 := hw'.2
            rw [orV_t] at h1
            exact h1)
        | false :: w', hw' => S2 w' (by
            have h1 := hw'.2
            rw [orV_f] at h1
            exact h1))

/-- The hierarchy contradiction for an or-verifier: both sides sound on the chain inputs, and on each
yes chain input one side complete. -/
theorem hier_or (A B : PE) (Vp : List Ins) (e : PE) (V1 V2 : List Bool -> Bool)
    (he : forall n, pe e n <= pe A n) (hD : DecRM Vp e (orV V1 V2))
    (hS1 : forall n, n <= pow2 (Kc B (encP Vp)) -> forall w,
      V1 (enc (zc (encP Vp) n) w) = true -> Ld A B (zc (encP Vp) n) = true)
    (hS2 : forall n, n <= pow2 (Kc B (encP Vp)) -> forall w,
      V2 (enc (zc (encP Vp) n) w) = true -> Ld A B (zc (encP Vp) n) = true)
    (hC : forall n, n <= pow2 (Kc B (encP Vp)) -> Ld A B (zc (encP Vp) n) = true ->
      Or (Exists fun w : List Bool => w.length + 1 <= pe B (zc (encP Vp) n).length /\
            V1 (enc (zc (encP Vp) n) w) = true)
         (Exists fun w : List Bool => w.length + 1 <= pe B (zc (encP Vp) n).length /\
            V2 (enc (zc (encP Vp) n) w) = true)) : False :=
  Found.Pnp2201.hier_fin A B Vp e (orV V1 V2) he hD (fun n hn =>
    or_iff V1 V2 (Ld A B (zc (encP Vp) n) = true) (zc (encP Vp) n) (pe B (zc (encP Vp) n).length)
      (hS1 n hn) (hS2 n hn) (hC n hn))

end Found.Pnp2206

#print axioms Found.Pnp2206.pick
#print axioms Found.Pnp2206.orV
#print axioms Found.Pnp2206.orV_t
#print axioms Found.Pnp2206.orV_f
#print axioms Found.Pnp2206.orV_nil
#print axioms Found.Pnp2206.or_iff
#print axioms Found.Pnp2206.hier_or
