import Attack
/-! Direct contraction of the attack in the X basis on R and the Z basis
on S. This second route requires no hypothesis on auxiliary moments.
u, v are the parities of the selected prefix and suffix of a ket label.
z is its queried bit. The bra label differs exactly when Charlie acts.
The spectators trace out to one. -/
namespace Attack.Circuit
def pm (x : Bool) : Int := if x then -1 else 1

-- The two controlled-Z signs on S, Bob's measured X on R (its X-basis
-- index has flipped once per selected gate), and Charlie's suffix Z's.
def raw (u v z bob charlie a b : Bool) : Int :=
  pm (z && b) * pm ((z ^^ charlie) && (b ^^ bob)) *
  pm (bob && (a ^^ u ^^ z ^^ v)) * pm (charlie && v)

theorem signs (u v z a b : Bool) :
    raw u v z true false a b = pm (u ^^ v) * testSign 1 a b ∧
    raw u v z false true a b = pm v * testSign 2 a b ∧
    raw u v z true true a b = pm u * testSign 3 a b := by
  revert u v z a b
  decide +kernel

theorem auxiliary (u v z : Bool) :
    contract 1 (raw u v z true false) = sc (pm (u ^^ v)*48) ∧
    contract 2 (raw u v z false true) = sc (pm v*48) ∧
    contract 3 (raw u v z true true) = sc (pm u*192) := by
  have b : raw u v z true false = fun a b => pm (u ^^ v)*testSign 1 a b :=
    funext fun a => funext fun b => (signs u v z a b).1
  have c : raw u v z false true = fun a b => pm v*testSign 2 a b :=
    funext fun a => funext fun b => (signs u v z a b).2.1
  have d : raw u v z true true = fun a b => pm u*testSign 3 a b :=
    funext fun a => funext fun b => (signs u v z a b).2.2
  rw [b,c,d]
  exact ⟨by cases (u ^^ v) <;> decide +kernel,
         by cases v <;> decide +kernel, by cases u <;> decide +kernel⟩

variable {A : Type*} [Ring A] [StarRing A]
def parity : List A → Bool
  | [] => false
  | _::w => !(parity w)
def sg (b : Bool) (x : A) := if b then -x else x
def bitOp (g : A) (z : Bool) := if z then g else 1
def word (l r : List A) (g : A) (z : Bool) := l.prod * bitOp g z * r.prod
def Good (g : A) (l : List A) := ∀ t ∈ l, Iso t ∧ g*t = -(t*g)

omit [StarRing A] in
lemma times_sg (b : Bool) (x y : A) : x * sg b y = sg b (x*y) := by
  cases b <;> simp [sg]
omit [StarRing A] in
lemma sg_times (b : Bool) (x y : A) : sg b x * y = sg b (x*y) := by
  cases b <;> simp [sg]
omit [StarRing A] in
lemma twice (b c : Bool) (x : A) : sg b (sg c x) = sg (b ^^ c) x := by
  cases b <;> cases c <;> simp [sg]

lemma prod (g : A) (l : List A) (h : Good g l) :
    Iso l.prod ∧ g*l.prod = sg (parity l) (l.prod*g) ∧
      l.prod*g = sg (parity l) (g*l.prod) := by
  induction l with
  | nil => simp [Iso,parity,sg]
  | cons t l ih =>
    obtain ⟨ut,ht⟩ := h t (by simp)
    obtain ⟨ul,hl,_⟩ := ih (fun a ha => h a (by simp [ha]))
    have hh : g*(t*l.prod) = sg (!(parity l)) (t*l.prod*g) := by
      rw [← mul_assoc,ht,neg_mul,mul_assoc,hl,times_sg,mul_assoc]
      cases parity l <;> simp [sg]
    exact ⟨ut.mul ul,hh,by rw [List.prod_cons,hh,parity,twice]; simp [sg]⟩

theorem ciphertext (l r : List A) (g : A) (z : Bool)
    (hg : Iso g) (sq : g*g = 1) (hl : Good g l) (hr : Good g r) :
    let x := word l r g z
    let y := word l r g (!z)
    star x*x = 1 ∧ star x*(g*x) = sg (parity l ^^ parity r) g ∧
    star y*x = sg (parity r) g ∧ star y*(g*x) = sg (parity l) 1 := by
  obtain ⟨ul,cl,_⟩ := prod g l hl
  obtain ⟨ur,cr,rc⟩ := prod g r hr
  have unit (a : Bool) : star (word l r g a) * word l r g a = 1 := by
    have ub : Iso (bitOp g a) := by cases a <;> simp [bitOp,Iso,show star g*g = 1 from hg]
    exact (ul.mul ub).mul ur
  have cb : g*bitOp g z = bitOp g z*g := by cases z <;> simp [bitOp]
  have flip : bitOp g z * g = bitOp g (!z) := by cases z <;> simp [bitOp,sq]
  have cross : g*word l r g z = sg (parity l ^^ parity r) (word l r g z*g) := by
    unfold word
    rw [← mul_assoc, ← mul_assoc,cl,sg_times,sg_times,mul_assoc l.prod g,cb,
      ← mul_assoc l.prod,mul_assoc _ g r.prod,cr,times_sg,twice,mul_assoc _ r.prod]
  have toggle : word l r g z * g = sg (parity r) (word l r g (!z)) := by
    unfold word
    rw [mul_assoc _ r.prod,rc,times_sg,← mul_assoc, mul_assoc l.prod (bitOp g z),flip]
  have flip' : word l r g z = sg (parity r) (word l r g (!z)*g) := by
    have e := congrArg (fun x => x*g) toggle
    dsimp at e
    rwa [mul_assoc,sq,mul_one,sg_times] at e
  have cy : star (word l r g (!z)) * word l r g z = sg (parity r) g := by
    rw [flip',times_sg,← mul_assoc,unit,one_mul]
  refine ⟨unit z,?_,cy,?_⟩
  · rw [cross,times_sg,← mul_assoc,unit,one_mul]
  · rw [cross,times_sg,← mul_assoc,cy,sg_times,sq,twice]
    cases parity l <;> cases parity r <;> rfl

-- E is the real part of the ciphertext expectation. These three properties
-- hold on every normalized state supported in the s-eigenspace of g.
noncomputable def branchScore (E : A → ℝ) (s : ℝ) (l r : List A) (g : A) (z : Bool) : ℝ :=
  let x := word l r g z
  let y := word l r g (!z)
  let c := raw (parity l) (parity r) z
  let h (t : Nat) (f : Bool → Bool → Int) := ((contract t f).a : ℝ) / 256
  (E (star x*x) + s*E (star x*(g*x))*h 1 (c true false) +
    s*E (star y*x)*h 2 (c false true) + E (star y*(g*x))*h 3 (c true true))/4

theorem branch (E : A → ℝ) (s : ℝ) (l r : List A) (g : A) (z : Bool)
    (hg : Iso g) (sq : g*g = 1) (hl : Good g l) (hr : Good g r)
    (h1 : E 1 = 1) (hn : ∀ a, E (-a) = -E a) (he : E g = s) (hs : s*s = 1) :
    branchScore E s l r g z = 17/32 := by
  obtain ⟨a,b,c,d⟩ := ciphertext l r g z hg sq hl hr
  obtain ⟨e,f,h⟩ := auxiliary (parity l) (parity r) z
  simp only [branchScore,a,b,c,d,e,f,h]
  cases parity l <;> cases parity r <;> norm_num [sg,sc,pm,hn,h1,he,hs,mul_neg]

theorem win {ι : Type*} (labels : Finset ι) (positive : labels.card ≠ 0)
    (E : A → ℝ) (s : ℝ) (l r : ι → List A) (g : A) (z : ι → Bool)
    (hg : Iso g) (sq : g*g = 1)
    (hl : ∀ i ∈ labels, Good g (l i)) (hr : ∀ i ∈ labels, Good g (r i))
    (h1 : E 1 = 1) (hn : ∀ a, E (-a) = -E a) (he : E g = s) (hs : s*s = 1) :
    (∑ i ∈ labels, branchScore E s (l i) (r i) g (z i)) / labels.card = 17/32 := by
  have equ : ∀ i ∈ labels, branchScore E s (l i) (r i) g (z i) = 17/32 :=
    fun i hi => branch E s _ _ _ _ hg sq (hl i hi) (hr i hi) h1 hn he hs
  rw [Finset.sum_congr rfl equ, Finset.sum_const, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr positive)]

#print axioms win
end Attack.Circuit
