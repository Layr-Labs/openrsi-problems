FROM python:3.12.11-bookworm@sha256:13c9584604a99ca134c4f41800f74ffc64ee6ac8cf555cf1e704a6087fc84f12 AS prepared
# Python's full Bookworm image supplies GCC, Make, binutils, libc headers and Git.
# All downloads are declared and SHA-256 verified by the checker before COPY.
# Build dependencies and the auditor from immutable source without candidates.
ENV PATH=/opt/lean/bin:/usr/local/bin:/usr/local/sbin:/usr/sbin:/usr/bin:/sbin:/bin
ENV LEAN_PREFIX=/opt/lean PYTHONDONTWRITEBYTECODE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
COPY .openrsi-downloads/ /opt/openrsi-downloads/
COPY dependency-lock.json mathlib-cache.json.gz prepare_dependencies.py /opt/dependency-recipe/
COPY content/problem/resources/upstream/lake-manifest.json /opt/dependency-recipe/upstream-lake-manifest.json
RUN ["python", "/opt/dependency-recipe/prepare_dependencies.py"]
RUN ["python", "-c", "import platform,subprocess,sys; assert sys.version_info[:3] == (3,12,11); assert platform.machine() in ('aarch64', 'x86_64'); v=subprocess.check_output(['lean','--version'],text=True); assert v.startswith('Lean (version 4.35.0,'),v; print(v); [subprocess.run([x,'--version'],check=True) for x in ('lake','gcc','make','git','ld')]; subprocess.run(['gcc','-x','c','-','-o','/tmp/toolchain-probe'],input=b'#include <stdint.h>\\nint main(void){return sizeof(uint64_t)!=8;}\\n',check=True); subprocess.run(['/tmp/toolchain-probe'],check=True)"]
COPY content/problem/resources/upstream/ /opt/consensus-upstream/
COPY prepare_libraries.py /opt/dependency-recipe/
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "setup"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "finish"]
# Record installed sizes in the retained build log, before attempting an export.
RUN ["du", "-sk", "/opt/lean", "/opt/consensus-dependencies", "/opt/consensus-template", "/opt/consensus-upstream"]

# Keep prepared layers for local development; publication sizing remains unqualified.
RUN ["python", "-c", "from pathlib import Path; assert not Path('/opt/openrsi-downloads').exists(); assert Path('/opt/consensus-template/audit-path.json').is_file(); assert Path('/opt/consensus-template/trusted-modules.txt').is_file(); assert Path('/opt/consensus-template/trusted-owners.json').is_file(); assert Path('/opt/consensus-dependencies/simulator/ORGANIZER_C.json').is_file()"]

# Runtime limits and verification notes must not invalidate library compilation.
COPY environment.json /opt/consensus-dependencies/environment.json
RUN ["python", "-c", "import json; from pathlib import Path; p=Path('/opt/consensus-dependencies'); a=json.loads((p/'environment.json').read_text()); b=json.loads((p/'dependency-lock.json').read_text()); assert a['dependencies'] == b['dependencies'], 'environment dependency declarations differ from dependency-lock.json'"]
