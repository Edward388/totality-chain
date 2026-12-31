/-
  T330 piece 3606. found/Pnp3606 -- H67 route (i), step 8f-7l (path P6): the shifted check on honest inputs.
  On an honest input x (the fields of the counter's question HitL of Pnp2676, then tr k, tr lw with k = m (l L + 1),
  lw = k + m), and a point g of length lw, the innermost check W0 at offset u says exactly: the window of ss at |u|
  fits, and the counter's single-seed test hitZ holds at g xor window (W0_hon). So Phi (Pnp3605) is the Lautemann
  statement "some ss of length R covers every point by a shifted hit", ready for Pnp3597.
    * win_len, hon, fld5, fld6, hIn_hon, W0_hon.
  CIC dependence: none.
-/
import found.Pnp3605
import found.Owf238
import found.Owf331
namespace Found.Pnp3606
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf19 (xorL)
open Found.Owf37 (tk dp)
open Found.Pnp3604 (W0 fld hIn')

theorem win_len (o lw : Nat) (ss : List Bool) (h : o + lw <= ss.length) : (tk lw (dp o ss)).length = lw := by
  match Nat.le.dest h with
  | ⟨j, hj⟩ =>
    have e : ss.length = o + (lw + j) := by rw [← Nat.add_assoc]; exact hj.symm
    have hd : (dp o ss).length = lw + j := Found.Owf37.len_dp o (lw + j) ss e
    exact Found.Owf331.tk_len_ge lw (dp o ss) (by rw [hd]; exact Nat.le_add_right lw j)

/-- the honest input of the counter. -/
def hon (l L n m : Nat) (Q D R : List Bool) : List Bool :=
  enc (tr (l * L)) (enc (tr l) (enc (enc (tr (n + 1)) (enc (tr L) Q)) (enc D (enc (tr m)
    (enc (tr (m * (l * L + 1))) (enc (tr (m * (l * L + 1) + m)) R))))))

theorem fld5 (l L n m : Nat) (Q D R : List Bool) : fld 5 (hon l L n m Q D R) = tr (m * (l * L + 1)) := by
  unfold hon
  rw [Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1,
    Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc0]

theorem fld6 (l L n m : Nat) (Q D R : List Bool) : fld 6 (hon l L n m Q D R) = tr (m * (l * L + 1) + m) := by
  unfold hon
  rw [Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1,
    Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc1, Found.Pnp3604.fld_enc0]

theorem hIn_hon (l L n m : Nat) (Q D R s t : List Bool) :
    hIn' (hon l L n m Q D R) s t = Found.Pnp2676.hIn l L n m Q D s t :=
  Found.Pnp3604.hIn_fld l L n m Q D _ s t

/-- **the shifted check on an honest input.** -/
theorem W0_hon (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (R ss g u : List Bool)
    (hg : g.length = m * (l * L + 1) + m) :
    W0 (enc (enc (enc (hon l L n m
        (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))
        (false :: Found.Pnp2654.zs (l * L)) R) ss) g) u) = true <->
      u.length + (m * (l * L + 1) + m) <= ss.length /\
      Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)
        (xorL g (tk (m * (l * L + 1) + m) (dp u.length ss))) = true := by
  let Q := enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))
  let x := hon l L n m Q (false :: Found.Pnp2654.zs (l * L)) R
  let k := m * (l * L + 1)
  let lw := k + m
  have e6 : (fld 6 x).length = lw := by
    show (fld 6 (hon l L n m Q (false :: Found.Pnp2654.zs (l * L)) R)).length = _
    rw [fld6, Found.Owf147.tr_len]
  have e5 : (fld 5 x).length = k := by
    show (fld 5 (hon l L n m Q (false :: Found.Pnp2654.zs (l * L)) R)).length = _
    rw [fld5, Found.Owf147.tr_len]
  have eW : W0 (enc (enc (enc x ss) g) u) =
      (Nat.ble (u.length + lw) ss.length &&
        Found.Pnp2676.HitL (hIn' x (tk k (Found.Owf20.rT g.length [true, true] (g ++ tk lw (dp u.length ss))))
          (dp k (Found.Owf20.rT g.length [true, true] (g ++ tk lw (dp u.length ss)))))) := by
    have hX : Found.Pnp3604.xX (enc (enc (enc x ss) g) u) = x := by
      show Found.Pnp261.fET (Found.Pnp261.fET (Found.Pnp261.fET (enc (enc (enc x ss) g) u))) = x
      rw [Found.Pnp261.fET_enc, Found.Pnp261.fET_enc, Found.Pnp261.fET_enc]
    have hS : Found.Pnp3604.xS (enc (enc (enc x ss) g) u) = ss := by
      show Found.Pnp266.wR (Found.Pnp261.fET (Found.Pnp261.fET (enc (enc (enc x ss) g) u))) = ss
      rw [Found.Pnp261.fET_enc, Found.Pnp261.fET_enc, Found.Pnp266.wR_enc]
    have hG : Found.Pnp3604.xG (enc (enc (enc x ss) g) u) = g := by
      show Found.Pnp266.wR (Found.Pnp261.fET (enc (enc (enc x ss) g) u)) = g
      rw [Found.Pnp261.fET_enc, Found.Pnp266.wR_enc]
    have hU : Found.Pnp3604.xU (enc (enc (enc x ss) g) u) = u := Found.Pnp266.wR_enc _ _
    unfold W0 Found.Pnp3604.hx Found.Pnp3604.win
    rw [hX, hS, hG, hU, e6, e5]
  show W0 (enc (enc (enc x ss) g) u) = true <-> _
  rw [eW]
  constructor
  · intro h
    have h2 := Found.Pnp1111.and_t _ _ h
    have hfit : u.length + lw <= ss.length := Nat.le_of_ble_eq_true h2.1
    have hw : (tk lw (dp u.length ss)).length = lw := win_len u.length lw ss hfit
    have hx : Found.Owf20.rT g.length [true, true] (g ++ tk lw (dp u.length ss)) = xorL g (tk lw (dp u.length ss)) :=
      Found.Owf238.rT_xor g _ g.length rfl (by rw [hw]; exact hg.symm)
    have hl : (xorL g (tk lw (dp u.length ss))).length = k + m := by rw [Found.Owf19.len_xorL g _ (by rw [hw]; exact hg), hw]
    have hs : (tk k (xorL g (tk lw (dp u.length ss)))).length = m * (l * L + 1) := Found.Owf37.len_tk k m _ hl
    refine ⟨hfit, ?_⟩
    have h3 := h2.2
    rw [hx, hIn_hon] at h3
    have h4 := (Found.Pnp2676.hit_HitL n L l m f q _ _ hs).1 h3
    rw [Found.Owf37.tk_dp] at h4
    exact h4
  · intro ⟨hfit, hh⟩
    have hw : (tk lw (dp u.length ss)).length = lw := win_len u.length lw ss hfit
    have hx : Found.Owf20.rT g.length [true, true] (g ++ tk lw (dp u.length ss)) = xorL g (tk lw (dp u.length ss)) :=
      Found.Owf238.rT_xor g _ g.length rfl (by rw [hw]; exact hg.symm)
    have hl : (xorL g (tk lw (dp u.length ss))).length = k + m := by rw [Found.Owf19.len_xorL g _ (by rw [hw]; exact hg), hw]
    have hs : (tk k (xorL g (tk lw (dp u.length ss)))).length = m * (l * L + 1) := Found.Owf37.len_tk k m _ hl
    rw [Nat.ble_eq_true_of_le hfit, hx, hIn_hon]
    have hh' : Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)
        (tk k (xorL g (tk lw (dp u.length ss))) ++ dp k (xorL g (tk lw (dp u.length ss)))) = true := by
      rw [Found.Owf37.tk_dp]; exact hh
    exact (Found.Pnp2676.hit_HitL n L l m f q _ _ hs).2 hh'

end Found.Pnp3606

#print axioms Found.Pnp3606.win_len
#print axioms Found.Pnp3606.fld5
#print axioms Found.Pnp3606.fld6
#print axioms Found.Pnp3606.hIn_hon
#print axioms Found.Pnp3606.W0_hon
