import sys
import verify_all as V

qs = [int(x) for x in sys.argv[1:]]
for q in qs:
    ok1 = V.check_iso(q)
    ok2 = V.check_trifree(q)
    ok3, gbad = V.check_maximality(q)
    fails, missing = V.check_all_certs(q)
    status = "ALL OK" if (ok1 and ok2 and ok3 and not fails and not missing) else \
        f"iso={ok1} tri={ok2} max={ok3}({gbad}) certfails={fails} missing={missing}"
    print(f"q={q}: {status}", flush=True)
