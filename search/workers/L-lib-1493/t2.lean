import Mathlib
example (K M w d : ℕ) (h : d = K + K * M) (h2 : K = 4*w+1) : K * M + 2*w + 2*w + 1 ≤ d := by omega
example (v Q x : ℕ) (h : x ≤ 2*Q + (2*v+2)*Q) : x ≤ (2*v+10)*Q := by nlinarith
