import math, random
# Weight of the new class: w(t) = (1/4+t^2)^k * int_S G_sigma(t-u) (1/4+u^2)^{-k} du, S = [-T,T].
def gl_nodes(n):
    # Gauss-Legendre nodes/weights on [-1,1] by Newton on Legendre polynomials
    xs, ws = [], []
    for i in range(1, n+1):
        x = math.cos(math.pi*(i-0.25)/(n+0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for j in range(2, n+1):
                p0, p1 = p1, ((2*j-1)*x*p1-(j-1)*p0)/j
            dp = n*(x*p1-p0)/(x*x-1)
            dx = p1/dp; x -= dx
            if abs(dx) < 1e-15: break
        xs.append(x); ws.append(2/((1-x*x)*dp*dp))
    return xs, ws
X, W = gl_nodes(300)
def integrate(f, a, b):
    m, h = (a+b)/2, (b-a)/2
    return h*sum(wi*f(m+h*xi) for xi, wi in zip(X, W))
def G(s, u): return math.exp(-u*u/(s*s))/(s*math.sqrt(math.pi))
def w(t, k, s, T):
    # split S into pieces of length <= 4 sigma for quadrature accuracy near the Gaussian peak
    tot = 0.0; a = -T
    while a < T:
        b = min(T, a + max(4*s, 0.5))
        tot += integrate(lambda u: G(s, t-u)*((0.25+t*t)/(0.25+u*u))**k, a, b); a = b
    return tot
for k in (2, 3):
    for T in (0.5, 1.0, 3.0):
        for s in (0.3, 0.1, 0.03):
            grid = [i*0.005*(T+6*s) for i in range(0, 401)]
            vals = [w(t, k, s, T) for t in grid]
            sup = max(vals)
            # c_k from the proof: int G_sigma(v) [(1+2|v|+4v^2)^k - 1] dv / sigma
            ck = integrate(lambda v: G(s, v)*((1+2*abs(v)+4*v*v)**k-1), -8*s, 8*s)/s
            # L^1 error int |w - 1_S| on [0, T+8s] times 2
            l1 = 2*(integrate(lambda t: abs(w(t,k,s,T)-1), 0, T) + integrate(lambda t: w(t,k,s,T), T, T+8*s))
            l1bound = 2*T*ck*s + 2*s/math.sqrt(math.pi)
            print(f"k={k} T={T} sigma={s}: sup w = {sup:.6f}  1+c_k sigma = {1+ck*s:.6f} (c_k={ck:.3f})  "
                  f"L1 = {l1:.5f}  bound = {l1bound:.5f}  m(w)*2pi/|S| = {(2*integrate(lambda t: w(t,k,s,T),0,T+8*s))/(2*T):.5f}")
# off-line bound |1/4+z^2| <= (1/4+x^2)(1+2|y|)^2
random.seed(1); worst = 0
for _ in range(200000):
    x = random.uniform(-50, 50); y = random.uniform(-5, 5)
    lhs = abs(0.25 + complex(x, y)**2); rhs = (0.25+x*x)*(1+2*abs(y))**2
    worst = max(worst, lhs/rhs)
print("max |1/4+z^2| / ((1/4+x^2)(1+2|y|)^2) over random z:", worst)
# ratio bound r(t,u) <= 1+2d+4d^2, d=|t-u|
worst = 0
for _ in range(200000):
    u = random.uniform(-20, 20); d = random.uniform(0, 3); t = u + random.choice((-1,1))*d
    worst = max(worst, ((0.25+t*t)/(0.25+u*u))/(1+2*d+4*d*d))
print("max r(t,u)/(1+2d+4d^2):", worst)
