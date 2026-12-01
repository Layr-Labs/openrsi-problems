ARG OPENRSI_DEPENDENCIES
FROM ${OPENRSI_DEPENDENCIES}
ENV PYTHONDONTWRITEBYTECODE=1
COPY build.py score.py submission_io.py callback_transport.py build_adapter.py /opt/problem/
COPY content/problem/resources/upstream/verifier/check_submission.py content/problem/resources/upstream/verifier/executable_policy.py /opt/problem/policy/
COPY stages/ /opt/problem/stages/
RUN ["python", "/opt/problem/build_adapter.py"]
